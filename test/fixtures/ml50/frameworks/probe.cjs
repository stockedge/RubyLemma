const app = require("./server");
const server = app.listen(0, "127.0.0.1", async () => {
  try {
    for (const days of [1, 0, "bad"]) {
      const result = await fetch("http://127.0.0.1:" + server.address().port + "/leave/approve", {
        method: "POST", headers: {"Content-Type": "application/json"}, body: JSON.stringify({days})
      });
      const text = await result.text();
      console.log(JSON.stringify([days, result.status, text === '{"status":"approved"}']));
    }
  } finally {
    server.close();
  }
});
