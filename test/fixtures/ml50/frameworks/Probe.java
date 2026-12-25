import com.example.leave.LeaveController;
import com.example.leave.LeavePolicy;
import org.springframework.context.annotation.AnnotationConfigApplicationContext;
import org.springframework.test.web.servlet.setup.MockMvcBuilders;
import static org.springframework.test.web.servlet.request.MockMvcRequestBuilders.post;

class Probe {
    public static void main(String[] args) throws Exception {
        try (var ctx = new AnnotationConfigApplicationContext(LeaveController.class, LeavePolicy.class)) {
            var client = MockMvcBuilders.standaloneSetup(ctx.getBean(LeaveController.class)).build();
            for (int days : new int[]{1, 0, 11}) {
                var result = client.perform(post("/leave/7/approve").param("days", Integer.toString(days)))
                    .andReturn().getResponse();
                System.out.printf("[%d,%d,%b]%n", days, result.getStatus(),
                                  result.getContentAsString().equals("approved"));
            }
        }
    }
}
