import time
from datetime import datetime

import requests

APP_URL = "https://simulatorloto.onrender.com/"

INTERVAL_SECONDS =  10*60
TIMEOUT_SECONDS = 45

def log(msg):
    now = datetime.now()  # noqa: DTZ005
    print(f"[{now.strftime('%Y-%m-%d %H:%M:%S %z')}] {msg}")

def ping():
    for attempt in range(1, 3):
        try:
            r = requests.get(APP_URL, timeout=TIMEOUT_SECONDS)
            log(f"Attempt {attempt}: HTTP {r.status_code}")
            return
        except requests.RequestException as e:
            log(f"Attempt {attempt}: eroare - {e}")
            time.sleep(10)

while True:
    ping()
    time.sleep(INTERVAL_SECONDS)
