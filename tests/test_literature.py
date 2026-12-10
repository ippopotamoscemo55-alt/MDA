from mda.literature import arxiv

FEED = """<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom">
  <entry>
    <id>http://arxiv.org/abs/1234.5678v1</id>
    <published>2020-01-02T00:00:00Z</published>
    <title>Quotient spaces of
      Hausdorff spaces</title>
    <summary>We study when a quotient space of a Hausdorff space is Hausdorff.</summary>
    <author><name>A. Author</name></author>
    <author><name>B. Author</name></author>
  </entry>
</feed>"""


def test_parse_feed():
    e = arxiv.parse_feed(FEED)[0]
    assert e["external_id"] == "1234.5678v1" and e["year"] == 2020
    assert e["title"] == "Quotient spaces of Hausdorff spaces" and len(e["authors"]) == 2


def test_query_and_relevance():
    form = {"type": "preservation", "property": "T2", "construction": "quotient"}
    assert arxiv.query_for(form) == 'all:"Hausdorff" AND all:"quotient space"'
    assert arxiv.relevance(arxiv.parse_feed(FEED)[0], form) == 1.0


def test_search_stores_and_links_without_changing_status(store):
    form = {"type": "preservation", "property": "T2", "construction": "quotient"}
    sid = store.add_statement("q", form=form, status="conjecture")
    calls = []

    def fake(query, n):
        calls.append(query)
        return arxiv.parse_feed(FEED)

    r = arxiv.search_for_statement(store, sid, fetcher=fake)
    arxiv.search_for_statement(store, sid, fetcher=fake)
    assert r["found"] == 1 and len(calls) == 2
    assert len(arxiv.links(store, "statement", sid)) == 1
    assert store.counts()["literature"] == 1
    assert store.statement(sid)["status"] == "conjecture"
