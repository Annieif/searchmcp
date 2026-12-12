FROM node:20-slim

WORKDIR /app
COPY server.js package.json ./

ENV PORT=7860 \
    MCP_TRANSPORT=http

EXPOSE 7860

CMD ["node", "server.js", "--http", "--host", "0.0.0.0"]