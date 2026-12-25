const routes = [];

function registerRoute(path) {
  routes.push(path);
}

module.exports = { routes, registerRoute };
