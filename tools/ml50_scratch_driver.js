"use strict";
async function execute(project, rows, guard) {
    const vm = new VirtualMachine();
    await vm.loadProject(JSON.stringify(project));
    const runtime = vm.runtime;
    runtime.currentStepTime = 1000;
    const vars = runtime.getTargetForStage().variables;
    const result = [];
    for (const [raw, idx] of rows) {
        const valid = guard ? guard.raw.includes(raw) && guard.idx.includes(idx) :
            (typeof raw === "boolean" || (typeof raw === "number" && Number.isInteger(raw) && Math.abs(raw) <= 20) ||
            (typeof raw === "string" && (["junk", " ", "", "007", "0x10", "+3"].includes(raw) ||
             (Number.isInteger(Number(raw)) && Math.abs(Number(raw)) <= 20 &&
              String(Number(raw)) === raw)))) &&
            ["-1","0","1","2","3","4","last","2.9","junk","","01"].includes(idx);
        if (!valid) {
            result.push("guard");
            continue;
        }
        vars.raw.value = raw;
        vars.idx.value = idx;
        vars.score.value = vars.pass.value = vars.done.value = 0;
        vm.greenFlag();
        const ticks = [];
        for (let step = 0; step < 4; step++) {
            runtime._step();
            ticks.push([vars.score.value, vars.pass.value, vars.done.value, runtime.threads.length].join(","));
        }
        if (runtime.threads.length) throw new Error("non-quiescent project");
        result.push(ticks.join("|"));
    }
    vm.quit();
    return result;
}
(async () => {
    const output = [];
    for (const job of jobs) output.push(await execute(job.project, job.rows, job.guard));
    document.getElementById("result").textContent = JSON.stringify([navigator.userAgent,output]);
})().catch(e => { document.getElementById("result").textContent = "FAILED " + String(e); });
