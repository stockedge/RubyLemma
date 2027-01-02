"use strict";

const fs = require("node:fs");
const path = require("node:path");

async function main() {
  const [quint, model, inputPath] = process.argv.slice(2);
  if (!quint || !model || !inputPath || process.argv.length !== 5) {
    throw new Error("usage: rf36_quint_evaluator.cjs QUINT_BIN MODEL INPUTS_JSON");
  }

  const quintPackage = path.resolve(path.dirname(quint), "..", "@informalsystems", "quint");
  const version = JSON.parse(fs.readFileSync(path.join(quintPackage, "package.json"), "utf8")).version;
  if (version !== "0.35.0") throw new Error(`expected pinned Quint 0.35.0, found ${version}`);

  const calls = JSON.parse(fs.readFileSync(inputPath, "utf8"));
  if (!Array.isArray(calls) || calls.length === 0) {
    throw new Error("Quint inputs must be a nonempty expression array");
  }

  const commands = require(path.join(quintPackage, "dist/src/cliCommands.js"));
  const frontend = require(path.join(quintPackage, "dist/src/parsing/quintParserFrontend.js"));
  const visitors = require(path.join(quintPackage, "dist/src/ir/IRVisitor.js"));
  const evaluatorApi = require(path.join(quintPackage, "dist/src/runtime/impl/evaluator.js"));
  const traceApi = require(path.join(quintPackage, "dist/src/runtime/trace.js"));
  const rngApi = require(path.join(quintPackage, "dist/src/rng.js"));

  const unwrap = (result, stage) => {
    if (result.isLeft()) throw new Error(`${stage}: ${JSON.stringify(result.value)}`);
    return result.value;
  };
  const loaded = unwrap(await commands.load({ input: model }), "load");
  const parsed = unwrap(await commands.parse(loaded), "parse");
  const typed = unwrap(await commands.typecheck(parsed), "typecheck");

  const rng = rngApi.newRng(36n);
  const evaluator = new evaluatorApi.Evaluator(
    typed.resolver.table,
    traceApi.newTraceRecorder(0, rng),
    rng,
  );
  const outcomes = [];
  for (const [index, call] of calls.entries()) {
    const parsedCall = frontend.parseExpressionOrDeclaration(
      call,
      `<rf36-call-${index}>`,
      typed.idGen,
      typed.sourceMap,
    );
    if (parsedCall.kind !== "expr") throw new Error(`call ${index} did not parse as an expression`);
    visitors.walkExpression(typed.resolver, parsedCall.expr);
    if (typed.resolver.errors.length !== 0) {
      throw new Error(`call ${index} name resolution failed: ${JSON.stringify(typed.resolver.errors)}`);
    }
    evaluator.updateTable(typed.resolver.table);
    const result = evaluator.evaluate(parsedCall.expr);
    if (result.isLeft()) throw new Error(`call ${index} runtime failure: ${JSON.stringify(result.value)}`);
    if (result.value.kind !== "str") throw new Error(`call ${index} returned ${result.value.kind}, expected str`);
    outcomes.push(result.value.value);
  }

  process.stdout.write(`${JSON.stringify(outcomes)}\n`);
}

main().catch((error) => {
  process.stderr.write(`${error.stack || error.message}\n`);
  process.exitCode = 1;
});
