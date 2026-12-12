FROM node:20-slim

WORKDIR /app
COPY server.js package.json ./

CMD ["node", "server.js"]