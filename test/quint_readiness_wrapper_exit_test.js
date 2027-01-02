'use strict'

const assert = require('node:assert/strict')
const test = require('node:test')
const { isManagedVerify, wrapperExitCode } = require('../tools/quint-readiness-wrapper.js')

test('manages the default TLC, explicit TLC, and Apalache verification endpoints', () => {
  assert.equal(isManagedVerify(['verify', 'model.qnt']), true)
  assert.equal(isManagedVerify(['verify', 'model.qnt', '--backend=tlc']), true)
  assert.equal(isManagedVerify(['verify', 'model.qnt', '--backend=apalache']), true)
  assert.equal(isManagedVerify(['--version']), false)
  assert.equal(isManagedVerify(['verify', 'model.qnt', '--backend=unsupported']), false)
})

test('preserves an actual Quint exit code only after confirmed cleanup', () => {
  assert.equal(wrapperExitCode({ code: 0, signal: null }, true), 0)
  assert.equal(wrapperExitCode({ code: 3, signal: null }, true), 3)
  assert.equal(wrapperExitCode({ code: 0, signal: null }, false), 1)
})

test('missing exit codes and signal termination are failures', () => {
  assert.equal(wrapperExitCode({ code: null, signal: null }, true), 1)
  assert.equal(wrapperExitCode({ code: null, signal: 'SIGTERM' }, true), 1)
})
