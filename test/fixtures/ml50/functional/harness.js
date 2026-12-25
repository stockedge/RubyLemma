"use strict";
let ticks = 0;
const fault = tag => { throw new Error(tag); };
const tick = f => { ticks++; return f(); };
const apply = (f, arg) => f(arg);
const add = (a, b) => {
  if (![a, b, a + b].every(Number.isSafeInteger)) fault("unsupported");
  return a + b;
};
const memo = f => {
  let ready = false, value;
  return () => {
    if (!ready) { value = f(); ready = true; }
    return value;
  };
};
function probe(label, mode, run) {
  ticks = 0;
  let result;
  try { result = String(run()); }
  catch (err) {
    if (!["loop", "forced"].includes(err.message)) throw err;
    result = err.message;
  }
  console.log(JSON.stringify([label, mode, result, ticks]));
}
