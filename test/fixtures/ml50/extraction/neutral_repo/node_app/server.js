const express = require("express");
const app = express();

app.post("/leave/approve", express.json(), (req, res) => {
  const days = req.body?.days;
  if (!Number.isSafeInteger(days)) return res.sendStatus(400);
  if (days < 1) {
    res.status(422).json({ error: "days must be positive" });
    return;
  }
  res.json({ status: "approved" });
});

module.exports = app;
if (require.main === module) app.listen(3000, "127.0.0.1");
