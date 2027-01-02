import { decision } from "./policy";

declare function require(name: "node:fs"): { readFileSync(fd: number, encoding: "utf8"): string };
declare const process: { exit(code: number): never };

const input = require("node:fs").readFileSync(0, "utf8");
const lines = input.split(/\r?\n/);
if (lines[lines.length - 1] === "") lines.pop();
if (lines.length === 0) process.exit(2);

const rows = lines.map(line => {
  const match = /^([0-3]) (0|[1-9][0-9]{0,2})$/.exec(line);
  if (!match || Number(match[2]) > 751) process.exit(2);
  return decision(Number(match[1]), Number(match[2]));
});
for (const row of rows) console.log(JSON.stringify(row));
