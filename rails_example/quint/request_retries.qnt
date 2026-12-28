// One authorized owner, one key per fresh scenario, valid leave amounts.
// The replay driver inserts only inputs. It checks each resulting ITF state.
module request_retries {
  type Call = { fresh: bool, key: str, days: int }
  pure val calls: List[Call] = [/* calls */]

  var cursor: int
  var stored_key: str
  var stored_days: int
  var status: int
  var audits: int
  var used: int

  action init = all {
    cursor' = 0, stored_key' = "", stored_days' = 0,
    status' = 0, audits' = 0, used' = 0,
  }

  action step = {
    val req = calls.nth(cursor)
    all {
      req.fresh or req.key == stored_key,
      cursor' = cursor + 1,
      stored_key' = if (req.fresh) req.key else stored_key,
      stored_days' = if (req.fresh) req.days else stored_days,
      status' = if (req.fresh) 201 else if (req.days == stored_days) 200 else 409,
      audits' = if (req.fresh) 1 else audits,
      used' = used,
    }
  }
}
