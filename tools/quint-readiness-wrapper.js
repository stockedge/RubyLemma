'use strict'

// External, opt-in Windows wrapper for the pinned local Quint/Apalache install.
// It waits for a real gRPC reflection response before invoking Quint, whose
// bundled client uses a fixed five-second reflection RPC deadline.
const childProcess = require('child_process')
const fs = require('fs')
const net = require('net')
const os = require('os')
const path = require('path')

const repoRoot = path.resolve(__dirname, '..')
const configuredQuintCli = process.env.QUINT_CLI
const defaultQuintBin = path.join(repoRoot, 'tools', 'quint', 'node_modules', '.bin', 'quint.cmd')
const realQuintBin = configuredQuintCli || defaultQuintBin
const quintRoot = path.resolve(path.dirname(realQuintBin), '..')
const quintCli = path.join(quintRoot, '@informalsystems', 'quint', 'dist', 'src', 'cli.js')
const reflectionProto = path.join(quintRoot, '@informalsystems', 'quint', 'dist', 'src', 'reflection.proto')
const quintApalache = require(path.join(quintRoot, '@informalsystems', 'quint', 'dist', 'src', 'apalache.js'))
const apalacheVersion = quintApalache.DEFAULT_APALACHE_VERSION_TAG
const quintHome = process.env.QUINT_HOME || path.join(os.homedir(), '.quint')
const apalacheBat = path.join(quintHome, `apalache-dist-${apalacheVersion}`, 'apalache', 'bin', 'apalache-mc.bat')
const grpc = require(path.join(quintRoot, '@grpc', 'grpc-js'))
const protoLoader = require(path.join(quintRoot, '@grpc', 'proto-loader'))

const reflectionPackage = protoLoader.loadSync(reflectionProto, {
  keepCase: true,
  longs: String,
  enums: String,
  defaults: true,
  oneofs: true,
})
const reflectionDescriptor = grpc.loadPackageDefinition(reflectionPackage)
const ReflectionService = reflectionDescriptor.grpc.reflection.v1alpha.ServerReflection

const reflectionDeadlineMs = 5000
const readinessDeadlineMs = 120000
const retryPauseMs = 500
let ownedApalache = null

function logError(message) {
  process.stderr.write(`[quint-local-wrapper] ${message}\n`)
}

function parseEndpoint(args) {
  const arg = args.find((value) => value.startsWith('--server-endpoint='))
  if (!arg) return null
  const value = arg.slice('--server-endpoint='.length)
  const match = /^([a-zA-Z0-9.]*):([0-9]+)$/.exec(value)
  if (!match) throw new Error(`unsupported server endpoint ${JSON.stringify(value)}`)
  const port = Number.parseInt(match[2], 10)
  if (port < 1 || port > 65535) throw new Error(`invalid server port ${port}`)
  return { arg, host: match[1] || 'localhost', port }
}

function listenOnce(host, port) {
  return new Promise((resolve) => {
    const server = net.createServer()
    server.once('error', (error) => {
      if (['EAFNOSUPPORT', 'EADDRNOTAVAIL', 'EINVAL'].includes(error.code)) resolve(true)
      else resolve(false)
    })
    server.listen(port, host, () => server.close(() => resolve(true)))
  })
}

async function portIsFree(port) {
  const ipv4 = await listenOnce('127.0.0.1', port)
  if (!ipv4) return false
  const ipv6 = await listenOnce('::1', port).catch(() => true)
  return ipv6
}

async function ephemeralPort() {
  const server = net.createServer()
  await new Promise((resolve, reject) => {
    server.once('error', reject)
    server.listen(0, '127.0.0.1', resolve)
  })
  const port = server.address().port
  await new Promise((resolve) => server.close(resolve))
  return port
}

function sleep(milliseconds) {
  return new Promise((resolve) => setTimeout(resolve, milliseconds))
}

function reflectionReadyOnce(host, port) {
  return new Promise((resolve) => {
    const client = new ReflectionService(`${host}:${port}`, grpc.credentials.createInsecure())
    const call = client.ServerReflectionInfo({ deadline: new Date(Date.now() + reflectionDeadlineMs) })
    let settled = false
    const finish = (ready) => {
      if (settled) return
      settled = true
      call.end()
      client.close()
      resolve(ready)
    }
    call.once('data', (response) => {
      const descriptors = response.file_descriptor_response?.file_descriptor_proto
      finish(Array.isArray(descriptors) && descriptors.length > 0)
    })
    call.once('error', () => finish(false))
    call.write({ file_containing_symbol: 'shai.cmdExecutor.CmdExecutor' })
  })
}

async function waitForReflection(child, host, port) {
  const endAt = Date.now() + readinessDeadlineMs
  while (Date.now() < endAt) {
    if (child.exitCode !== null || child.signalCode !== null) {
      throw new Error(`owned Apalache process exited before gRPC reflection became ready (code=${child.exitCode}, signal=${child.signalCode})`)
    }
    if (await reflectionReadyOnce(host, port)) return
    await sleep(retryPauseMs)
  }
  throw new Error(`gRPC reflection did not become ready at ${host}:${port} within ${readinessDeadlineMs}ms`)
}

function spawnQuint(args) {
  return new Promise((resolve, reject) => {
    const child = childProcess.spawn(process.execPath, [quintCli, ...args], {
      cwd: process.cwd(),
      stdio: 'inherit',
      windowsHide: true,
    })
    child.once('error', reject)
    child.once('exit', (code, signal) => resolve({ code, signal }))
  })
}

function taskkillOwnedTree(child) {
  if (!child.pid || child.exitCode !== null || child.signalCode !== null) return
  const result = childProcess.spawnSync('taskkill.exe', [
    '/PID', String(child.pid), '/T', '/F',
  ], { stdio: 'ignore', windowsHide: true, timeout: 15000 })
  if (result.error) throw result.error
}

process.on('exit', () => {
  if (ownedApalache) {
    try { taskkillOwnedTree(ownedApalache) } catch (_) { /* best-effort owned-tree cleanup */ }
  }
})

for (const [signal, exitCode] of [['SIGINT', 130], ['SIGTERM', 143]]) {
  process.on(signal, () => {
    if (ownedApalache) {
      try { taskkillOwnedTree(ownedApalache) } catch (_) { /* best-effort owned-tree cleanup */ }
    }
    process.exit(exitCode)
  })
}

async function waitForChildExit(child, timeoutMs) {
  if (child.exitCode !== null || child.signalCode !== null) return true
  return new Promise((resolve) => {
    const timer = setTimeout(() => resolve(false), timeoutMs)
    child.once('exit', () => {
      clearTimeout(timer)
      resolve(true)
    })
  })
}

async function waitForPortClose(port, timeoutMs = 15000) {
  const deadline = Date.now() + timeoutMs
  let freeSince = null
  while (Date.now() < deadline) {
    if (await portIsFree(port)) {
      freeSince ??= Date.now()
      if (Date.now() - freeSince >= 500) return true
    } else {
      freeSince = null
    }
    await sleep(100)
  }
  return false
}

async function stopOwnedServer(child, port, stdoutFd, stderrFd, tempDir) {
  let stopped = false
  let portClosed = false
  let stdout = ''
  let stderr = ''
  try {
    taskkillOwnedTree(child)
    stopped = await waitForChildExit(child, 15000)
    portClosed = await waitForPortClose(port)
    if (!stopped || !portClosed) {
      logError(`owned Apalache cleanup not confirmed (pid=${child.pid}, child_exit=${stopped}, port_closed=${portClosed})`)
    }
  } catch (error) {
    logError(`could not stop owned Apalache process ${child.pid}: ${error.message}`)
  } finally {
    if (ownedApalache === child && stopped && portClosed) ownedApalache = null
    for (const fd of [stdoutFd, stderrFd]) {
      if (fd !== null) {
        try { fs.closeSync(fd) } catch (_) { /* already closed */ }
      }
    }
    try { stdout = fs.readFileSync(path.join(tempDir, 'apalache-server.stdout.log'), 'utf8') } catch (_) { /* empty output */ }
    try { stderr = fs.readFileSync(path.join(tempDir, 'apalache-server.stderr.log'), 'utf8') } catch (_) { /* empty output */ }
    try { fs.rmSync(tempDir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 }) } catch (_) { /* temp log is diagnostic only */ }
  }
  return { stopped: stopped && portClosed, stdout, stderr }
}

function isManagedVerify(args) {
  if (args[0] !== 'verify') return false
  const backendArg = args.find((value) => value.startsWith('--backend='))
  if (!backendArg) return true // Quint's default backend is TLC.
  return ['tlc', 'apalache'].includes(backendArg.slice('--backend='.length))
}

function wrapperExitCode(result, cleanupStopped = true) {
  if (!cleanupStopped) return 1
  return Number.isInteger(result.code) ? result.code : 1
}

async function main() {
  const args = process.argv.slice(2)
  if (!fs.existsSync(realQuintBin)) throw new Error(`pinned QUINT_CLI is missing: ${realQuintBin}`)
  if (!fs.existsSync(quintCli)) throw new Error(`pinned Quint CLI JavaScript entrypoint is missing: ${quintCli}`)
  if (!isManagedVerify(args)) {
    const result = await spawnQuint(args)
    process.exitCode = wrapperExitCode(result)
    return
  }
  if (!fs.existsSync(apalacheBat)) throw new Error(`pinned Apalache launcher is missing: ${apalacheBat}`)

  const endpoint = parseEndpoint(args)
  const port = endpoint ? endpoint.port : await ephemeralPort()
  const host = endpoint ? endpoint.host : 'localhost'
  if (!(await portIsFree(port))) throw new Error(`refusing to use already occupied endpoint ${host}:${port}`)

  const tempDir = fs.mkdtempSync(path.join(os.tmpdir(), 'quint-owned-server-'))
  const stdoutPath = path.join(tempDir, 'apalache-server.stdout.log')
  const stderrPath = path.join(tempDir, 'apalache-server.stderr.log')
  const stdoutFd = fs.openSync(stdoutPath, 'a')
  const stderrFd = fs.openSync(stderrPath, 'a')
  const commandLine = `""${apalacheBat}" server --port=${port}"`
  const server = childProcess.spawn(process.env.ComSpec || 'cmd.exe', ['/d', '/s', '/c', commandLine], {
    cwd: process.cwd(),
    stdio: ['ignore', stdoutFd, stderrFd],
    windowsHide: true,
    windowsVerbatimArguments: true,
  })
  ownedApalache = server
  let quintResult = { code: 1, signal: null }
  let ready = false
  try {
    await waitForReflection(server, host, port)
    ready = true
    const quintArgs = endpoint ? args : [...args, `--server-endpoint=${host}:${port}`]
    quintResult = await spawnQuint(quintArgs)
  } finally {
    const cleanup = await stopOwnedServer(server, port, stdoutFd, stderrFd, tempDir)
    if (cleanup.stdout) process.stdout.write(cleanup.stdout)
    if (cleanup.stderr) process.stderr.write(cleanup.stderr)
    if (!ready && !cleanup.stdout && !cleanup.stderr) {
      logError('Apalache exited before gRPC reflection became ready without producing a startup log')
    }
    if (!cleanup.stopped && quintResult.code === 0) {
      logError('verification command passed but owned server termination was not confirmed')
    }
    process.exitCode = wrapperExitCode(quintResult, cleanup.stopped)
  }
}

if (require.main === module) {
  main().catch((error) => {
    logError(error.message)
    process.exitCode = 1
  })
}

module.exports = { isManagedVerify, wrapperExitCode }
