FROM node:20-slim

WORKDIR /home/user/app
COPY ./ /home/user/app

ENV PORT=7860 \
    MCP_TRANSPORT=http

EXPOSE 7860

CMD ["node", "server.js"]