using Microsoft.AspNetCore.Mvc;
using System.ComponentModel.DataAnnotations;

namespace NeutralApp.Controllers;

[ApiController]
[Route("api/[controller]")]
public class LeaveController : ControllerBase
{
    public class RequestData
    {
        [Range(1, 365)] public int Days { get; set; }
    }

    [HttpPost("approve")]
    public IActionResult Approve([FromQuery] RequestData input)
    {
        int Days = input.Days;
        if (Days <= 0)
        {
            return BadRequest("days must be positive");
        }
        return Ok("approved");
    }
}
