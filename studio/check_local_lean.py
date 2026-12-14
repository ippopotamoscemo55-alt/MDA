"""End-to-end check with a local server, Chromium, Node and Lean."""
import os
import tempfile
import threading
from playwright.sync_api import sync_playwright
from lean_service import check_source, verify_request

with tempfile.TemporaryDirectory() as home:
    os.environ["MDA_STUDIO_HOME"] = home
    import server
    server.init()
    http = server.ThreadingHTTPServer(("127.0.0.1", 0), server.Handler)
    threading.Thread(target=http.serve_forever, daemon=True).start()
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=os.getenv("CHROMIUM"))
        p = browser.new_page()
        p.on("pageerror", lambda e: print(e))
        p.set_default_timeout(12000)
        p.goto(f"http://127.0.0.1:{http.server_port}")
        p.wait_for_function("document.body.dataset.ready")
        p.select_option("#scenario", "1")
        p.click("#solve")
        p.wait_for_selector("#answer .badge:has-text('Verificato da Lean')")
        assert "IIT Guwahati" in p.inner_text("#answer")
        p.click("[data-section=lab]")
        p.evaluate("""() => {loadConfig({...read(),source:'(all x X (eq x x))',
         goal:'(all A S (open A))',depth:0,max:1,rules:'',size:2,strategy:'profiles-v1'})}""")
        p.click("#go")
        p.wait_for_function("job?.status==='done'")
        p.click("[data-tab=verify]")
        p.wait_for_selector("#verify .badge:has-text('Verificato da Lean')")
        p.locator('#verify summary').filter(has_text='confuta la regola generale').first.click()
        p.wait_for_selector("#verify .badge:has-text('Verificato da Lean · MDAWitness.refutation')",timeout=30000)
        assert p.evaluate("job.config.strategy==='profiles-v1'")
        p.evaluate("""() => {loadConfig({...read(),source:'(and (all x X (closed (sing x))) (all A S (open A)))',
         goal:'(all x X (closed (sing x)))'})}""")
        p.click("#go")
        p.wait_for_function("job?.status==='done' && job.config.source.startsWith('(and ')")
        p.click("[data-tab=verify]")
        p.wait_for_selector("#verify .badge:has-text('Verificato da Lean · general')")
        p.click('[data-section=library]')
        p.fill('#term','BASE_CRITERION')
        p.get_by_text('Prova generale in Lean',exact=False).first.click()
        p.wait_for_selector("#entries .badge:has-text('Verificato da Lean · MDA.General.selected')")
        p.click('[data-section=start]')
        p.click('#tryPair')
        p.select_option('#assume','T2')
        p.select_option('#requireProp','T1')
        p.click('#solve')
        p.locator('#answer summary').filter(has_text='Prova generale in Lean').first.click()
        p.wait_for_selector("#answer .badge:has-text('Verificato da Lean · MDA.General.selected')")
        browser.close()
    http.shutdown()
    http.server_close()
    case = dict(kind="cofinite",left="(all x X (closed (sing x)))",right="(all A S (open A))")
    assert verify_request(case)["status"]=="verified"
    assert verify_request(case)["status"]=="verified" and check_source.cache_info().hits
    assert verify_request(dict(case,kind="general"))["status"]=="unsupported"
    assert verify_request(dict(case,kind="logic"))["status"]=="unsupported"
    assert verify_request(dict(case,right=case["left"]))["status"]=="unsupported"
    assert verify_request(dict(case,left="(all x X (open x))"))["status"]=="unsupported"
    try:
        verify_request(dict(case,source="invalid"))
    except ValueError:
        pass
    else:
        raise AssertionError("Raw code accepted")
    print("Local Lean OK, finite and infinite, cache and negative controls")
