from fastapi import FastAPI, HTTPException, Query

app = FastAPI()


@app.post("/leave/{request_id}/approve")
def approve_leave(request_id: int, days: int = Query(ge=1)):
    if days < 1:
        raise HTTPException(status_code=422, detail="days must be positive")
    return {"status": "approved", "request_id": request_id}
