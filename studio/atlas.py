"""Read-only projection of the original network, never running migrations."""
import base64
import gzip
import json
import sqlite3
from pathlib import Path


def snapshot(path):
    conn = sqlite3.connect(Path(path).resolve().as_uri()+'?mode=ro', uri=True)
    conn.row_factory = sqlite3.Row
    def rows(table, fields='*'):
        return [{k:v for k,v in dict(r).items() if v is not None}
                for r in conn.execute(f'SELECT {fields} FROM {table} ORDER BY rowid')]
    try:
        conn.execute("BEGIN")
        nodes = rows('rete_nodes')
        for n in nodes:
            n['extra'] = json.loads(n.get('extra') or '{}')
            for k in ('created_at','updated_at'):
                n.pop(k,None)
        ids = {n['id'] for n in nodes}
        if any(n.get('genitore') and n['genitore'] not in ids for n in nodes):
            raise ValueError('Genitore assente')
        return dict(version=1, nodes=nodes,
                    bridges=[list(r) for r in conn.execute('select source_id,target_id from rete_ponti order by source_id,target_id')],
                    changes=rows('rete_state_changes'),tasks=rows('rete_compiti'),
                    provenance=rows('rete_imports','source,sha256,imported_at'))
    finally:
        conn.close()


def embedded(path):
    raw = json.dumps(snapshot(path),separators=(',',':'),ensure_ascii=False).encode()
    packed = bytearray(gzip.compress(raw,compresslevel=9,mtime=0))
    packed[9] = 255  # OS-neutral identifier
    return base64.b64encode(packed).decode()
