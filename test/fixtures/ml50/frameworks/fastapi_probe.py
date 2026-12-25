import json
import os
import sys

sys.path.insert(0, os.getcwd())
from fastapi.testclient import TestClient
from app.main import app

with TestClient(app) as client:
    for days in (1, 0, "bad"):
        response = client.post("/leave/7/approve", params={"days": days})
        print(json.dumps([days, response.status_code,
                          response.json() == {"status": "approved", "request_id": 7}]))
