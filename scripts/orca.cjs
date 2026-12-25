const { spawnSync } = require("node:child_process");
const { existsSync } = require("node:fs");
const path = require("node:path");

const [role, ...args] = process.argv.slice(2);
const task = args.join(" ").trim();
if (!["start", "worker", "review", "smoke"].includes(role) || (!task && ["worker", "review"].includes(role))) {
  console.error("node scripts/orca.cjs start [task] | worker <task> | review <task> | smoke");
  process.exit(2);
}
const root = path.resolve(__dirname, "..");
const gemini = "gemini-pro-orchestrator";
const deepseek = "opencode-go/deepseek-v4.1-flash";
const rules = `Follow AGENTS.md and the requested scope. Never push, merge, close issues,
publish a PR or change billing without explicit user permission. Do not expose credentials.
Report changes, commands, exit codes, test counts, evidence and remaining gaps concisely.
Missing dependencies are blocked; unproved results are unknown.`;

function launch(command, argv, cwd) {
  const result = spawnSync(command, argv, { cwd, stdio: [role === "worker" ? "ignore" : "inherit", "inherit", "inherit"], shell: false });
  if (result.error) console.error(result.error.message);
  process.exit(result.status ?? 1);
}

if (role === "smoke") {
  launch("agy", ["--model", gemini, "--print-timeout", "180s", "-p",
    `Run exactly this one terminal command and return its actual stdout or the error.
Do not use other tools or change files. Do not guess the result.
node scripts/orca.cjs worker "No tools or file operations. Reply with only the product of 137 and 83."`], root);
}

if (role === "worker") {
  // Keep the caller's worktree. Bypass npm's cmd shim for literal multiline prompts.
  let cli = "opencode";
  if (process.platform === "win32") {
    const native = path.join(process.env.APPDATA, "npm/node_modules/@opencode/cli/bin/opencode.exe");
    cli = existsSync(native) ? native : "opencode.exe";
  }
  launch(cli, ["run", "--model", deepseek, "--agent", "implementation",
    `You are the assigned worker. Do not delegate further or commit.
${rules}
Assignment:
${task}`], process.cwd());
}

const instructions = role === "review" ?
  "Review only. Do not edit files or delegate. Identify defects with file and line references." :
  `You own planning, architecture, dependencies, progress and final review.
Delegate investigation, implementation, Lean proofs, tests, docs and repairs to DeepSeek
by executing this command from the intended working directory:
node "${__filename}" worker "assignment"
Use shell-safe quoting. Specify purpose, context, allowed files, exclusions, approach,
acceptance criteria, verification commands and expected report. Require baseline tests.
Do not substitute built-in subagents. If delegation fails, report the blocker.
Default to sequential work. For independent parallel tasks use separate git worktrees
and disjoint files. Review and integrate accepted changes before final verification.
Reconsider the design after two failures on the same problem.
If no task is supplied, ask for one before taking action.`;

launch("agy", ["--model", gemini, "-i", `${instructions}
${rules}
Inspect git status, staged and unstaged diffs and new files yourself. Run relevant
Lean, runtime, differential, RSpec or Quint checks independently. Verify CI when applicable.
Never rely on worker claims alone. Check every acceptance criterion before accepting.
Respond in Japanese.
User request:
${task}`], root);
