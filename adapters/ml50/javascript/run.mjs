import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";

const {authorize} = await import(pathToFileURL(process.argv[2]));
const atoms = new Map([
  ["undef", undefined], ["null", null], ["empty", ""], ["space", " "],
  ["zero", "0"], ["one", "01"], ["two", "2"], ["negative", "-5"], ["malformed", "1.5"],
  ["invalid", {}], ["boolean", true]
]);
function decode(word) {
  if (atoms.has(word)) return atoms.get(word);
  if (word.startsWith("b")) return BigInt(word.slice(1));
  if (word.startsWith("n")) {
    const buf = Buffer.alloc(8);
    buf.writeBigUInt64BE(BigInt(word.slice(1)));
    return buf.readDoubleBE();
  }
  throw Error("invalid input");
}
for (const line of readFileSync(0, "utf8").trim().split("\n")) {
  const [active, id, expected, cost, quota] = line.split(" ");
  const args = [active === "1" ? true : active === "0" ? false : active,
    decode(id), decode(expected), decode(cost), quota === "invalid" ? 1 : BigInt(quota)];
  try {
    console.log(authorize(...args));
  } catch (error) {
    if (!(error instanceof SyntaxError || error instanceof TypeError)) throw error;
    console.log(error.name);
  }
}
