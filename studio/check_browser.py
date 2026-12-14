from playwright.sync_api import sync_playwright
from pathlib import Path
import json,subprocess,os,tempfile
work=tempfile.TemporaryDirectory()
with sync_playwright() as pw:
 b=pw.chromium.launch(executable_path=os.getenv('CHROMIUM'))
 def create():
  ctx=b.new_context(viewport=dict(width=1170,height=880),offline=True)
  p=ctx.new_page()
  p.set_default_timeout(12000)
  p.on('pageerror',lambda e: print('ERROR',str(e)))
  p.goto(Path('studio/MDA-Studio.html').resolve().as_uri())
  p.wait_for_function('document.body.dataset.ready')
  return p
 p=create()
 assert p.is_visible('#start') and not p.is_visible('#atlas')
 for width in [412,800,1024]:
  p.set_viewport_size(dict(width=width,height=850))
  assert p.evaluate('document.body.scrollWidth <= innerWidth')
  assert p.locator('#solve').bounding_box()['y'] < 850
 p.click('#solve')
 p.wait_for_selector('#answer .whyFailed')
 assert 'più forte' in p.inner_text('#answer')
 p.click('#answer .whyFailed summary')
 assert 'x =' in p.inner_text('#answer .whyFailed')
 p.get_by_text('Vedi nella rete').click()
 assert 'Prima della modifica' in p.inner_text('#card')
 p.click('[data-section=start]')
 p.get_by_text('Continua dalla variante').click()
 assert p.is_visible('#lab')
 assert p.input_value('#rules')=='' and p.input_value('#max')=='50'
 p.click('#go')
 p.wait_for_function("job?.status==='done' && job.rows.length>2")
 assert p.evaluate("job.config.parentRef && job.config.goal===''")
 assert p.input_value('#filter')=='best'
 assert 0<p.locator('#rows .node').count()<=3
 p.select_option('#filter','all')
 assert p.locator('#rows .node').count()==p.evaluate('job.rows.length')
 p.click('[data-section=start]')
 for i in ['1','2']:
  p.select_option('#scenario',i)
  p.click('#solve')
  p.wait_for_selector('#answer .teach')
  assert 'spazio infinito' in p.inner_text('#answer')
 p.click('#tryPair')
 p.select_option('#assume','T2')
 p.select_option('#requireProp','T1')
 p.click('#solve')
 p.wait_for_selector('#answer .teach')
 assert 'ogni spazio' in p.inner_text('#answer')
 p.click('#answer .primary')
 assert p.input_value('#assume')=='T1'
 p.reload()
 p.wait_for_function('document.body.dataset.ready')
 assert p.locator('#recentFocus button').count()==4
 p.locator('#recentFocus button').first.click()
 assert 'ogni spazio' in p.inner_text('#answer')
 p.click('[data-section=library]')
 p.locator('#entries .primary').first.click()
 assert p.input_value('#assume')=='T0'
 print('Guided experiments verified')
 p=create()
 p.click("[data-section=library]")
 assert p.locator("#entries article").count()==49
 p.click('#familyLab summary')
 assert 'Non è una base' in p.inner_text('#familyResult')
 assert 'Ricoprimento' in p.inner_text('#familyResult')
 p.click('#familyRepair')
 assert 'Non è una base' not in p.inner_text('#familyResult')
 assert p.locator('#familySets [aria-pressed=true]').count()==3
 p.locator('#familySets button').last.click()
 assert 'non sarà più una base' in p.inner_text('#familyResult')
 p.get_by_text('Riduci il ricoprimento',exact=True).click()
 assert 'Non è una base' in p.inner_text('#familyResult')
 assert p.locator('#familySets [aria-pressed=true]').count()==1
 p.get_by_text('Ripristina la famiglia',exact=True).click()
 assert p.locator('#familySets [aria-pressed=true]').count()==4
 p.click('#familyReset')
 p.select_option('#area','Famiglie')
 assert p.locator('#entries article').count()==4
 p.fill('#term','OPEN_UNION')
 p.click('#entries .editEntry')
 assert p.is_visible('#familyLimit') and '℘(℘(X))' in p.inner_text('#parsed')
 p.select_option('#notation','human')
 assert 'famiglia' in p.inner_text('#parsed')
 p.click('[data-section=library]')
 p.select_option('#area','')
 p.fill("#term","@boundary")
 assert p.locator("#entries article").count()==1
 p.click("#entries summary")
 p.wait_for_selector("#entries .witness")
 p.click("#entries .editEntry")
 assert "@boundary" in p.input_value("#source")
 p=create()
 p.click('[data-section=lab]')
 assert p.evaluate("properties.map(a=>engine.validate(engine.parse(a[1]))).length")==49
 p.click('#guided summary')
 p.select_option('#first','1')
 p.select_option('#second','-1')
 p.click('#compose')
 assert p.locator('#guided').evaluate('e=>e.open')
 assert 'apri_stato' in p.input_value('#rules')
 p.select_option('#notation','human')
 assert 'per ogni' in p.inner_text('#parsed')
 p.click('#editor summary')
 p.locator('#branches button').first.click()
 p.locator('#choices summary').first.click()
 p.locator('#choices button').first.click()
 assert p.input_value('#source').startswith('(ex ')
 p.click('#undoMove')
 assert p.input_value('#source').startswith('(all ')
 p.click('#redoMove')
 assert p.evaluate('''() => {
   const c=read();loadConfig(c);
   if(edits.length!==1)return false;
   c.manual.steps[0].term='(all Z S (open Z))';restoreEdits(c);
   if(edits.length)return false;
   return true
 }''')
 p.evaluate("loadConfig({...read(),source:'(all x X (closed (sing x)))'})")
 p.locator('#branches button').first.click()
 p.locator('#choices summary').first.click()
 p.locator('#choices button').first.click()
 assert p.input_value('#source').startswith('(ex ')
 p.click('#undoMove')
 p.check('#structural')
 p.click('#go')
 p.wait_for_function("job?.status==='done'")
 p.click('[data-tab=verify]')
 p.get_by_text('Confronta con il corpus',exact=False).first.click()
 p.get_by_text('Stesso profilo finito',exact=False).first.click()
 assert p.evaluate("job.rows.some(r=>r.transformation)")
 p.get_by_role('button',name='Discreto',exact=True).first.click()
 p.wait_for_function("job?.status==='done' && job.config.depth===0")
 assert p.evaluate("job.rows.length===1 && job.config.goal==='(all A S (open A))'")
 p.evaluate("witnessView(document.body,{n:2,opens:[[],[0],[0,1]]})")
 p.locator('body > .witness button').last.click()
 assert p.locator('body > .witness .inside').count()==2
 for width in [412,800,1024]:
  p.set_viewport_size(dict(width=width,height=820))
  assert p.evaluate('document.body.scrollWidth <= innerWidth')
 p=create()
 p.select_option('#notation','human')
 p.click('[data-section=campaign]')
 p.get_by_text('Riproduci la campagna di riferimento').click()
 p.get_by_text('Riproduci 92 ricerche').click()
 p.wait_for_function('Network.size===3391',timeout=120000)
 print('92 runs OK')
 p.reload()
 p.wait_for_function('document.body.dataset.ready')
 assert p.input_value('#notation')=='human'
 assert p.evaluate('Network.size')==3391
 p=create()
 p.click('#moreTools summary')
 p.click('[data-section=register]')
 p.click('#showFormal')
 assert p.locator('#regList .passage').count()==4
 p.click('#showIssues');print(p.locator('#regList').inner_text()[:180])
 p.select_option('#notation','human')
 p.click('[data-section=campaign]')
 p.get_by_text('Riproduci la campagna di riferimento').click()
 p.get_by_text('Riproduci 19 ricerche').click()
 p.wait_for_function('Network.size===1805',timeout=120000)
 assert p.evaluate('Network.size')==1805
 p=create()
 p.select_option('#notation','human')
 p.click('[data-section=campaign]')
 p.click('#setAll')
 p.click('#beginCampaign')
 p.wait_for_function("!$('beginCampaign').disabled",timeout=120000)
 print(p.locator('#campaignState').inner_text()[-300:])
 print('states',p.locator('#campaignState p').count(),'network',p.evaluate('Network.size'))
 p.screenshot(path=work.name+'/runnet.png')
 p.click('#moreTools summary')
 with p.expect_download() as save:p.click('#backup')
 save.value.save_as(work.name+'/network.json')
 arch=json.load(open(work.name+'/network.json'))
 print('archive',len(arch['runs']),sum(len(j['rows']) for j in arch['runs']))
 assert len(arch['runs'])>=12
 assert not any(r['conflict'] for j in arch['runs'] for r in j['rows'])
 row=next(j for j in arch['runs'] if j['config']['anchor']=='T0')
 p.evaluate('x=>Network.openNode(x)','L-'+row['id']+'-0')
 with p.expect_download() as lean:p.get_by_text('Esporta certificato Lean').first.click()
 lean.value.save_as(work.name+'/FromApp.lean')
 subprocess.run([os.getenv('LEAN','lean'),work.name+'/FromApp.lean'],check=True)
 q=create();q.set_input_files('#backupFile',work.name+'/network.json')
 q.wait_for_function("!$('recover').disabled",timeout=120000)
 print('restored',q.evaluate('Network.size'),q.locator('#notice').inner_text()[:100])
 assert q.evaluate('Network.size')==p.evaluate('Network.size')
 q.set_input_files('#backupFile',work.name+'/network.json')
 q.wait_for_function("!$('recover').disabled")
 assert q.evaluate('Network.size')==p.evaluate('Network.size')
 print('duplicate import OK')
 # Run the same campaign uninterrupted, paused + reopened, and via JSON.
 def snapshot(page,name):
  page.click('#moreTools summary')
  with page.expect_download() as save:page.click('#backup')
  file=work.name+'/'+name+'.json'
  save.value.save_as(file)
  return json.load(open(file))
 def signature(archive):
  return [(j['config']['name'],[(r['formula'],r['bits'],r['parent']) for r in j['rows']]) for j in archive['runs']]
 def finished(page):
  page.wait_for_function("!$('beginCampaign').disabled && $('resumeBox').hidden",timeout=120000)
 p=create()
 p.click('[data-section=campaign]')
 p.click('#beginCampaign')
 finished(p)
 expected=signature(snapshot(p,'baseline'))
 assert len(expected)>=3
 p=create()
 p.click('[data-section=campaign]')
 p.check('#stepCampaign')
 p.click('#beginCampaign')
 p.wait_for_function("!$('resumeBox').hidden && !$('resumeCampaign').disabled")
 partial=snapshot(p,'partial')
 assert len(partial['runs'])==1 and partial['plan']['queue']
 ctx=p.context
 url=p.url
 p.close()
 p=ctx.new_page()
 p.goto(url)
 p.wait_for_function('document.body.dataset.ready')
 p.click('[data-section=campaign]')
 p.click('#resumeCampaign')
 finished(p)
 reopened=snapshot(p,'reopened')
 assert signature(reopened)==expected and reopened['runs'][0]['id']==partial['runs'][0]['id']
 q=create()
 q.set_input_files('#backupFile',work.name+'/partial.json')
 q.wait_for_function("!$('resumeBox').hidden && !$('resumeCampaign').disabled")
 q.click('#resumeCampaign')
 finished(q)
 assert signature(snapshot(q,'imported'))==expected
 print('Campaign resumed from IndexedDB and JSON',len(expected))
 # Force a pause at the first saved batch, while the first search is unfinished.
 t=create()
 t.click('[data-section=campaign]')
 t.evaluate("""() => {
   const watch=new MutationObserver(()=>{
    if($('planNext').textContent.includes('già verificate')){
     watch.disconnect();$('cancelCampaign').click()
    }
   });
   watch.observe($('planNext'),{childList:true});
 }""")
 t.click('#beginCampaign')
 t.wait_for_function("!$('resumeBox').hidden && !$('resumeCampaign').disabled",timeout=12000)
 saved=snapshot(t,'incomplete')
 assert saved['plan']['replayTo']>0 and not saved['runs']
 assert 'checkpoint' not in saved['plan']
 t.reload()
 t.wait_for_function('document.body.dataset.ready')
 t.click('#pausedLink')
 assert 'già verificate' in t.inner_text('#planNext')
 t.click('#resumeCampaign')
 finished(t)
 assert signature(snapshot(t,'local_complete'))==expected
 u=create()
 u.set_input_files('#backupFile',work.name+'/incomplete.json')
 u.wait_for_function("!$('resumeBox').hidden && !$('resumeCampaign').disabled",timeout=12000)
 assert 'già verificate' in u.inner_text('#planNext')
 u.click('#resumeCampaign')
 finished(u)
 assert signature(snapshot(u,'external_complete'))==expected
 print('Mid-search resume OK with IDB and recomputed JSON cursor')
