FROM python:3.11-slim

WORKDIR /app
COPY server.py ./

ENV PYTHONUNBUFFERED=1 \
    PYTHONIOENCODING=utf-8

EXPOSE 7860

CMD ["sh", "-c", "python -u server.py --http --host 0.0.0.0 --port ${PORT:-7860}"]