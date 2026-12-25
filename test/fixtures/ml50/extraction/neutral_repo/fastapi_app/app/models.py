from pydantic import BaseModel, Field


class LeaveRequest(BaseModel):
    days: int = Field(ge=1, le=365)
