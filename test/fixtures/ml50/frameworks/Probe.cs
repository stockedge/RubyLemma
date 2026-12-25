public static class Probe
{
    public static async Task Run(WebApplication app)
    {
        app.Urls.Clear();
        app.Urls.Add("http://127.0.0.1:0");
        await app.StartAsync();
        try
        {
            using var client = new HttpClient { BaseAddress = new Uri(app.Urls.Single()) };
            foreach (var days in new[] { 1, 0, 366 })
            {
                using var response = await client.PostAsync("/api/leave/approve?Days=" + days, null);
                var body = await response.Content.ReadAsStringAsync();
                Console.WriteLine(System.Text.Json.JsonSerializer.Serialize(
                    new object[] { days, (int)response.StatusCode, body == "approved" }));
            }
        }
        finally { await app.StopAsync(); }
    }
}
