import OMAReductions.R_oeis_a236966_R1_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a236966_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro q r hlo hhi hq hr heq h7 hm1 hm2 hm4
  have hr' : r = (q - 1) / 2 := by omega
  have hcases : q = 719 ∨ q = 839 ∨ q = 887 ∨ q = 983 := by
    interval_cases q
    case «601» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «602» =>
      exact absurd hq (by decide +kernel)
    case «603» =>
      exact absurd hq (by decide +kernel)
    case «604» =>
      exact absurd hq (by decide +kernel)
    case «605» =>
      exact absurd hq (by decide +kernel)
    case «606» =>
      exact absurd hq (by decide +kernel)
    case «607» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «608» =>
      exact absurd hq (by decide +kernel)
    case «609» =>
      exact absurd hq (by decide +kernel)
    case «610» =>
      exact absurd hq (by decide +kernel)
    case «611» =>
      exact absurd hq (by decide +kernel)
    case «612» =>
      exact absurd hq (by decide +kernel)
    case «613» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «614» =>
      exact absurd hq (by decide +kernel)
    case «615» =>
      exact absurd hq (by decide +kernel)
    case «616» =>
      exact absurd hq (by decide +kernel)
    case «617» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «618» =>
      exact absurd hq (by decide +kernel)
    case «619» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «620» =>
      exact absurd hq (by decide +kernel)
    case «621» =>
      exact absurd hq (by decide +kernel)
    case «622» =>
      exact absurd hq (by decide +kernel)
    case «623» =>
      exact absurd hq (by decide +kernel)
    case «624» =>
      exact absurd hq (by decide +kernel)
    case «625» =>
      exact absurd hq (by decide +kernel)
    case «626» =>
      exact absurd hq (by decide +kernel)
    case «627» =>
      exact absurd hq (by decide +kernel)
    case «628» =>
      exact absurd hq (by decide +kernel)
    case «629» =>
      exact absurd hq (by decide +kernel)
    case «630» =>
      exact absurd hq (by decide +kernel)
    case «631» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «632» =>
      exact absurd hq (by decide +kernel)
    case «633» =>
      exact absurd hq (by decide +kernel)
    case «634» =>
      exact absurd hq (by decide +kernel)
    case «635» =>
      exact absurd hq (by decide +kernel)
    case «636» =>
      exact absurd hq (by decide +kernel)
    case «637» =>
      exact absurd hq (by decide +kernel)
    case «638» =>
      exact absurd hq (by decide +kernel)
    case «639» =>
      exact absurd hq (by decide +kernel)
    case «640» =>
      exact absurd hq (by decide +kernel)
    case «641» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «642» =>
      exact absurd hq (by decide +kernel)
    case «643» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «644» =>
      exact absurd hq (by decide +kernel)
    case «645» =>
      exact absurd hq (by decide +kernel)
    case «646» =>
      exact absurd hq (by decide +kernel)
    case «647» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «648» =>
      exact absurd hq (by decide +kernel)
    case «649» =>
      exact absurd hq (by decide +kernel)
    case «650» =>
      exact absurd hq (by decide +kernel)
    case «651» =>
      exact absurd hq (by decide +kernel)
    case «652» =>
      exact absurd hq (by decide +kernel)
    case «653» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «654» =>
      exact absurd hq (by decide +kernel)
    case «655» =>
      exact absurd hq (by decide +kernel)
    case «656» =>
      exact absurd hq (by decide +kernel)
    case «657» =>
      exact absurd hq (by decide +kernel)
    case «658» =>
      exact absurd hq (by decide +kernel)
    case «659» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «660» =>
      exact absurd hq (by decide +kernel)
    case «661» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «662» =>
      exact absurd hq (by decide +kernel)
    case «663» =>
      exact absurd hq (by decide +kernel)
    case «664» =>
      exact absurd hq (by decide +kernel)
    case «665» =>
      exact absurd hq (by decide +kernel)
    case «666» =>
      exact absurd hq (by decide +kernel)
    case «667» =>
      exact absurd hq (by decide +kernel)
    case «668» =>
      exact absurd hq (by decide +kernel)
    case «669» =>
      exact absurd hq (by decide +kernel)
    case «670» =>
      exact absurd hq (by decide +kernel)
    case «671» =>
      exact absurd hq (by decide +kernel)
    case «672» =>
      exact absurd hq (by decide +kernel)
    case «673» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «674» =>
      exact absurd hq (by decide +kernel)
    case «675» =>
      exact absurd hq (by decide +kernel)
    case «676» =>
      exact absurd hq (by decide +kernel)
    case «677» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «678» =>
      exact absurd hq (by decide +kernel)
    case «679» =>
      exact absurd hq (by decide +kernel)
    case «680» =>
      exact absurd hq (by decide +kernel)
    case «681» =>
      exact absurd hq (by decide +kernel)
    case «682» =>
      exact absurd hq (by decide +kernel)
    case «683» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «684» =>
      exact absurd hq (by decide +kernel)
    case «685» =>
      exact absurd hq (by decide +kernel)
    case «686» =>
      exact absurd hq (by decide +kernel)
    case «687» =>
      exact absurd hq (by decide +kernel)
    case «688» =>
      exact absurd hq (by decide +kernel)
    case «689» =>
      exact absurd hq (by decide +kernel)
    case «690» =>
      exact absurd hq (by decide +kernel)
    case «691» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «692» =>
      exact absurd hq (by decide +kernel)
    case «693» =>
      exact absurd hq (by decide +kernel)
    case «694» =>
      exact absurd hq (by decide +kernel)
    case «695» =>
      exact absurd hq (by decide +kernel)
    case «696» =>
      exact absurd hq (by decide +kernel)
    case «697» =>
      exact absurd hq (by decide +kernel)
    case «698» =>
      exact absurd hq (by decide +kernel)
    case «699» =>
      exact absurd hq (by decide +kernel)
    case «700» =>
      exact absurd hq (by decide +kernel)
    case «701» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «702» =>
      exact absurd hq (by decide +kernel)
    case «703» =>
      exact absurd hq (by decide +kernel)
    case «704» =>
      exact absurd hq (by decide +kernel)
    case «705» =>
      exact absurd hq (by decide +kernel)
    case «706» =>
      exact absurd hq (by decide +kernel)
    case «707» =>
      exact absurd hq (by decide +kernel)
    case «708» =>
      exact absurd hq (by decide +kernel)
    case «709» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «710» =>
      exact absurd hq (by decide +kernel)
    case «711» =>
      exact absurd hq (by decide +kernel)
    case «712» =>
      exact absurd hq (by decide +kernel)
    case «713» =>
      exact absurd hq (by decide +kernel)
    case «714» =>
      exact absurd hq (by decide +kernel)
    case «715» =>
      exact absurd hq (by decide +kernel)
    case «716» =>
      exact absurd hq (by decide +kernel)
    case «717» =>
      exact absurd hq (by decide +kernel)
    case «718» =>
      exact absurd hq (by decide +kernel)
    case «719» =>
      norm_num
    case «720» =>
      exact absurd hq (by decide +kernel)
    case «721» =>
      exact absurd hq (by decide +kernel)
    case «722» =>
      exact absurd hq (by decide +kernel)
    case «723» =>
      exact absurd hq (by decide +kernel)
    case «724» =>
      exact absurd hq (by decide +kernel)
    case «725» =>
      exact absurd hq (by decide +kernel)
    case «726» =>
      exact absurd hq (by decide +kernel)
    case «727» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «728» =>
      exact absurd hq (by decide +kernel)
    case «729» =>
      exact absurd hq (by decide +kernel)
    case «730» =>
      exact absurd hq (by decide +kernel)
    case «731» =>
      exact absurd hq (by decide +kernel)
    case «732» =>
      exact absurd hq (by decide +kernel)
    case «733» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «734» =>
      exact absurd hq (by decide +kernel)
    case «735» =>
      exact absurd hq (by decide +kernel)
    case «736» =>
      exact absurd hq (by decide +kernel)
    case «737» =>
      exact absurd hq (by decide +kernel)
    case «738» =>
      exact absurd hq (by decide +kernel)
    case «739» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «740» =>
      exact absurd hq (by decide +kernel)
    case «741» =>
      exact absurd hq (by decide +kernel)
    case «742» =>
      exact absurd hq (by decide +kernel)
    case «743» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «744» =>
      exact absurd hq (by decide +kernel)
    case «745» =>
      exact absurd hq (by decide +kernel)
    case «746» =>
      exact absurd hq (by decide +kernel)
    case «747» =>
      exact absurd hq (by decide +kernel)
    case «748» =>
      exact absurd hq (by decide +kernel)
    case «749» =>
      exact absurd hq (by decide +kernel)
    case «750» =>
      exact absurd hq (by decide +kernel)
    case «751» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «752» =>
      exact absurd hq (by decide +kernel)
    case «753» =>
      exact absurd hq (by decide +kernel)
    case «754» =>
      exact absurd hq (by decide +kernel)
    case «755» =>
      exact absurd hq (by decide +kernel)
    case «756» =>
      exact absurd hq (by decide +kernel)
    case «757» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «758» =>
      exact absurd hq (by decide +kernel)
    case «759» =>
      exact absurd hq (by decide +kernel)
    case «760» =>
      exact absurd hq (by decide +kernel)
    case «761» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «762» =>
      exact absurd hq (by decide +kernel)
    case «763» =>
      exact absurd hq (by decide +kernel)
    case «764» =>
      exact absurd hq (by decide +kernel)
    case «765» =>
      exact absurd hq (by decide +kernel)
    case «766» =>
      exact absurd hq (by decide +kernel)
    case «767» =>
      exact absurd hq (by decide +kernel)
    case «768» =>
      exact absurd hq (by decide +kernel)
    case «769» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «770» =>
      exact absurd hq (by decide +kernel)
    case «771» =>
      exact absurd hq (by decide +kernel)
    case «772» =>
      exact absurd hq (by decide +kernel)
    case «773» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «774» =>
      exact absurd hq (by decide +kernel)
    case «775» =>
      exact absurd hq (by decide +kernel)
    case «776» =>
      exact absurd hq (by decide +kernel)
    case «777» =>
      exact absurd hq (by decide +kernel)
    case «778» =>
      exact absurd hq (by decide +kernel)
    case «779» =>
      exact absurd hq (by decide +kernel)
    case «780» =>
      exact absurd hq (by decide +kernel)
    case «781» =>
      exact absurd hq (by decide +kernel)
    case «782» =>
      exact absurd hq (by decide +kernel)
    case «783» =>
      exact absurd hq (by decide +kernel)
    case «784» =>
      exact absurd hq (by decide +kernel)
    case «785» =>
      exact absurd hq (by decide +kernel)
    case «786» =>
      exact absurd hq (by decide +kernel)
    case «787» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «788» =>
      exact absurd hq (by decide +kernel)
    case «789» =>
      exact absurd hq (by decide +kernel)
    case «790» =>
      exact absurd hq (by decide +kernel)
    case «791» =>
      exact absurd hq (by decide +kernel)
    case «792» =>
      exact absurd hq (by decide +kernel)
    case «793» =>
      exact absurd hq (by decide +kernel)
    case «794» =>
      exact absurd hq (by decide +kernel)
    case «795» =>
      exact absurd hq (by decide +kernel)
    case «796» =>
      exact absurd hq (by decide +kernel)
    case «797» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «798» =>
      exact absurd hq (by decide +kernel)
    case «799» =>
      exact absurd hq (by decide +kernel)
    case «800» =>
      exact absurd hq (by decide +kernel)
    case «801» =>
      exact absurd hq (by decide +kernel)
    case «802» =>
      exact absurd hq (by decide +kernel)
    case «803» =>
      exact absurd hq (by decide +kernel)
    case «804» =>
      exact absurd hq (by decide +kernel)
    case «805» =>
      exact absurd hq (by decide +kernel)
    case «806» =>
      exact absurd hq (by decide +kernel)
    case «807» =>
      exact absurd hq (by decide +kernel)
    case «808» =>
      exact absurd hq (by decide +kernel)
    case «809» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «810» =>
      exact absurd hq (by decide +kernel)
    case «811» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «812» =>
      exact absurd hq (by decide +kernel)
    case «813» =>
      exact absurd hq (by decide +kernel)
    case «814» =>
      exact absurd hq (by decide +kernel)
    case «815» =>
      exact absurd hq (by decide +kernel)
    case «816» =>
      exact absurd hq (by decide +kernel)
    case «817» =>
      exact absurd hq (by decide +kernel)
    case «818» =>
      exact absurd hq (by decide +kernel)
    case «819» =>
      exact absurd hq (by decide +kernel)
    case «820» =>
      exact absurd hq (by decide +kernel)
    case «821» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «822» =>
      exact absurd hq (by decide +kernel)
    case «823» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «824» =>
      exact absurd hq (by decide +kernel)
    case «825» =>
      exact absurd hq (by decide +kernel)
    case «826» =>
      exact absurd hq (by decide +kernel)
    case «827» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «828» =>
      exact absurd hq (by decide +kernel)
    case «829» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «830» =>
      exact absurd hq (by decide +kernel)
    case «831» =>
      exact absurd hq (by decide +kernel)
    case «832» =>
      exact absurd hq (by decide +kernel)
    case «833» =>
      exact absurd hq (by decide +kernel)
    case «834» =>
      exact absurd hq (by decide +kernel)
    case «835» =>
      exact absurd hq (by decide +kernel)
    case «836» =>
      exact absurd hq (by decide +kernel)
    case «837» =>
      exact absurd hq (by decide +kernel)
    case «838» =>
      exact absurd hq (by decide +kernel)
    case «839» =>
      norm_num
    case «840» =>
      exact absurd hq (by decide +kernel)
    case «841» =>
      exact absurd hq (by decide +kernel)
    case «842» =>
      exact absurd hq (by decide +kernel)
    case «843» =>
      exact absurd hq (by decide +kernel)
    case «844» =>
      exact absurd hq (by decide +kernel)
    case «845» =>
      exact absurd hq (by decide +kernel)
    case «846» =>
      exact absurd hq (by decide +kernel)
    case «847» =>
      exact absurd hq (by decide +kernel)
    case «848» =>
      exact absurd hq (by decide +kernel)
    case «849» =>
      exact absurd hq (by decide +kernel)
    case «850» =>
      exact absurd hq (by decide +kernel)
    case «851» =>
      exact absurd hq (by decide +kernel)
    case «852» =>
      exact absurd hq (by decide +kernel)
    case «853» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «854» =>
      exact absurd hq (by decide +kernel)
    case «855» =>
      exact absurd hq (by decide +kernel)
    case «856» =>
      exact absurd hq (by decide +kernel)
    case «857» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «858» =>
      exact absurd hq (by decide +kernel)
    case «859» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «860» =>
      exact absurd hq (by decide +kernel)
    case «861» =>
      exact absurd hq (by decide +kernel)
    case «862» =>
      exact absurd hq (by decide +kernel)
    case «863» =>
      exact absurd (by norm_num : 863 % 7 = 2) hm2
    case «864» =>
      exact absurd hq (by decide +kernel)
    case «865» =>
      exact absurd hq (by decide +kernel)
    case «866» =>
      exact absurd hq (by decide +kernel)
    case «867» =>
      exact absurd hq (by decide +kernel)
    case «868» =>
      exact absurd hq (by decide +kernel)
    case «869» =>
      exact absurd hq (by decide +kernel)
    case «870» =>
      exact absurd hq (by decide +kernel)
    case «871» =>
      exact absurd hq (by decide +kernel)
    case «872» =>
      exact absurd hq (by decide +kernel)
    case «873» =>
      exact absurd hq (by decide +kernel)
    case «874» =>
      exact absurd hq (by decide +kernel)
    case «875» =>
      exact absurd hq (by decide +kernel)
    case «876» =>
      exact absurd hq (by decide +kernel)
    case «877» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «878» =>
      exact absurd hq (by decide +kernel)
    case «879» =>
      exact absurd hq (by decide +kernel)
    case «880» =>
      exact absurd hq (by decide +kernel)
    case «881» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «882» =>
      exact absurd hq (by decide +kernel)
    case «883» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «884» =>
      exact absurd hq (by decide +kernel)
    case «885» =>
      exact absurd hq (by decide +kernel)
    case «886» =>
      exact absurd hq (by decide +kernel)
    case «887» =>
      norm_num
    case «888» =>
      exact absurd hq (by decide +kernel)
    case «889» =>
      exact absurd hq (by decide +kernel)
    case «890» =>
      exact absurd hq (by decide +kernel)
    case «891» =>
      exact absurd hq (by decide +kernel)
    case «892» =>
      exact absurd hq (by decide +kernel)
    case «893» =>
      exact absurd hq (by decide +kernel)
    case «894» =>
      exact absurd hq (by decide +kernel)
    case «895» =>
      exact absurd hq (by decide +kernel)
    case «896» =>
      exact absurd hq (by decide +kernel)
    case «897» =>
      exact absurd hq (by decide +kernel)
    case «898» =>
      exact absurd hq (by decide +kernel)
    case «899» =>
      exact absurd hq (by decide +kernel)
    case «900» =>
      exact absurd hq (by decide +kernel)
    case «901» =>
      exact absurd hq (by decide +kernel)
    case «902» =>
      exact absurd hq (by decide +kernel)
    case «903» =>
      exact absurd hq (by decide +kernel)
    case «904» =>
      exact absurd hq (by decide +kernel)
    case «905» =>
      exact absurd hq (by decide +kernel)
    case «906» =>
      exact absurd hq (by decide +kernel)
    case «907» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «908» =>
      exact absurd hq (by decide +kernel)
    case «909» =>
      exact absurd hq (by decide +kernel)
    case «910» =>
      exact absurd hq (by decide +kernel)
    case «911» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «912» =>
      exact absurd hq (by decide +kernel)
    case «913» =>
      exact absurd hq (by decide +kernel)
    case «914» =>
      exact absurd hq (by decide +kernel)
    case «915» =>
      exact absurd hq (by decide +kernel)
    case «916» =>
      exact absurd hq (by decide +kernel)
    case «917» =>
      exact absurd hq (by decide +kernel)
    case «918» =>
      exact absurd hq (by decide +kernel)
    case «919» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «920» =>
      exact absurd hq (by decide +kernel)
    case «921» =>
      exact absurd hq (by decide +kernel)
    case «922» =>
      exact absurd hq (by decide +kernel)
    case «923» =>
      exact absurd hq (by decide +kernel)
    case «924» =>
      exact absurd hq (by decide +kernel)
    case «925» =>
      exact absurd hq (by decide +kernel)
    case «926» =>
      exact absurd hq (by decide +kernel)
    case «927» =>
      exact absurd hq (by decide +kernel)
    case «928» =>
      exact absurd hq (by decide +kernel)
    case «929» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «930» =>
      exact absurd hq (by decide +kernel)
    case «931» =>
      exact absurd hq (by decide +kernel)
    case «932» =>
      exact absurd hq (by decide +kernel)
    case «933» =>
      exact absurd hq (by decide +kernel)
    case «934» =>
      exact absurd hq (by decide +kernel)
    case «935» =>
      exact absurd hq (by decide +kernel)
    case «936» =>
      exact absurd hq (by decide +kernel)
    case «937» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «938» =>
      exact absurd hq (by decide +kernel)
    case «939» =>
      exact absurd hq (by decide +kernel)
    case «940» =>
      exact absurd hq (by decide +kernel)
    case «941» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «942» =>
      exact absurd hq (by decide +kernel)
    case «943» =>
      exact absurd hq (by decide +kernel)
    case «944» =>
      exact absurd hq (by decide +kernel)
    case «945» =>
      exact absurd hq (by decide +kernel)
    case «946» =>
      exact absurd hq (by decide +kernel)
    case «947» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «948» =>
      exact absurd hq (by decide +kernel)
    case «949» =>
      exact absurd hq (by decide +kernel)
    case «950» =>
      exact absurd hq (by decide +kernel)
    case «951» =>
      exact absurd hq (by decide +kernel)
    case «952» =>
      exact absurd hq (by decide +kernel)
    case «953» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «954» =>
      exact absurd hq (by decide +kernel)
    case «955» =>
      exact absurd hq (by decide +kernel)
    case «956» =>
      exact absurd hq (by decide +kernel)
    case «957» =>
      exact absurd hq (by decide +kernel)
    case «958» =>
      exact absurd hq (by decide +kernel)
    case «959» =>
      exact absurd hq (by decide +kernel)
    case «960» =>
      exact absurd hq (by decide +kernel)
    case «961» =>
      exact absurd hq (by decide +kernel)
    case «962» =>
      exact absurd hq (by decide +kernel)
    case «963» =>
      exact absurd hq (by decide +kernel)
    case «964» =>
      exact absurd hq (by decide +kernel)
    case «965» =>
      exact absurd hq (by decide +kernel)
    case «966» =>
      exact absurd hq (by decide +kernel)
    case «967» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «968» =>
      exact absurd hq (by decide +kernel)
    case «969» =>
      exact absurd hq (by decide +kernel)
    case «970» =>
      exact absurd hq (by decide +kernel)
    case «971» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «972» =>
      exact absurd hq (by decide +kernel)
    case «973» =>
      exact absurd hq (by decide +kernel)
    case «974» =>
      exact absurd hq (by decide +kernel)
    case «975» =>
      exact absurd hq (by decide +kernel)
    case «976» =>
      exact absurd hq (by decide +kernel)
    case «977» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «978» =>
      exact absurd hq (by decide +kernel)
    case «979» =>
      exact absurd hq (by decide +kernel)
    case «980» =>
      exact absurd hq (by decide +kernel)
    case «981» =>
      exact absurd hq (by decide +kernel)
    case «982» =>
      exact absurd hq (by decide +kernel)
    case «983» =>
      norm_num
    case «984» =>
      exact absurd hq (by decide +kernel)
    case «985» =>
      exact absurd hq (by decide +kernel)
    case «986» =>
      exact absurd hq (by decide +kernel)
    case «987» =>
      exact absurd hq (by decide +kernel)
    case «988» =>
      exact absurd hq (by decide +kernel)
    case «989» =>
      exact absurd hq (by decide +kernel)
    case «990» =>
      exact absurd hq (by decide +kernel)
    case «991» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «992» =>
      exact absurd hq (by decide +kernel)
    case «993» =>
      exact absurd hq (by decide +kernel)
    case «994» =>
      exact absurd hq (by decide +kernel)
    case «995» =>
      exact absurd hq (by decide +kernel)
    case «996» =>
      exact absurd hq (by decide +kernel)
    case «997» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «998» =>
      exact absurd hq (by decide +kernel)
    case «999» =>
      exact absurd hq (by decide +kernel)
    case «1000» =>
      exact absurd hq (by decide +kernel)
    case «1001» =>
      exact absurd hq (by decide +kernel)
    case «1002» =>
      exact absurd hq (by decide +kernel)
    case «1003» =>
      exact absurd hq (by decide +kernel)
    case «1004» =>
      exact absurd hq (by decide +kernel)
    case «1005» =>
      exact absurd hq (by decide +kernel)
    case «1006» =>
      exact absurd hq (by decide +kernel)
    case «1007» =>
      exact absurd hq (by decide +kernel)
    case «1008» =>
      exact absurd hq (by decide +kernel)
    case «1009» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1010» =>
      exact absurd hq (by decide +kernel)
    case «1011» =>
      exact absurd hq (by decide +kernel)
    case «1012» =>
      exact absurd hq (by decide +kernel)
    case «1013» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1014» =>
      exact absurd hq (by decide +kernel)
    case «1015» =>
      exact absurd hq (by decide +kernel)
    case «1016» =>
      exact absurd hq (by decide +kernel)
    case «1017» =>
      exact absurd hq (by decide +kernel)
    case «1018» =>
      exact absurd hq (by decide +kernel)
    case «1019» =>
      exact absurd (by norm_num : 1019 % 7 = 4) hm4
    case «1020» =>
      exact absurd hq (by decide +kernel)
    case «1021» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1022» =>
      exact absurd hq (by decide +kernel)
    case «1023» =>
      exact absurd hq (by decide +kernel)
    case «1024» =>
      exact absurd hq (by decide +kernel)
    case «1025» =>
      exact absurd hq (by decide +kernel)
    case «1026» =>
      exact absurd hq (by decide +kernel)
    case «1027» =>
      exact absurd hq (by decide +kernel)
    case «1028» =>
      exact absurd hq (by decide +kernel)
    case «1029» =>
      exact absurd hq (by decide +kernel)
    case «1030» =>
      exact absurd hq (by decide +kernel)
    case «1031» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1032» =>
      exact absurd hq (by decide +kernel)
    case «1033» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1034» =>
      exact absurd hq (by decide +kernel)
    case «1035» =>
      exact absurd hq (by decide +kernel)
    case «1036» =>
      exact absurd hq (by decide +kernel)
    case «1037» =>
      exact absurd hq (by decide +kernel)
    case «1038» =>
      exact absurd hq (by decide +kernel)
    case «1039» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1040» =>
      exact absurd hq (by decide +kernel)
    case «1041» =>
      exact absurd hq (by decide +kernel)
    case «1042» =>
      exact absurd hq (by decide +kernel)
    case «1043» =>
      exact absurd hq (by decide +kernel)
    case «1044» =>
      exact absurd hq (by decide +kernel)
    case «1045» =>
      exact absurd hq (by decide +kernel)
    case «1046» =>
      exact absurd hq (by decide +kernel)
    case «1047» =>
      exact absurd hq (by decide +kernel)
    case «1048» =>
      exact absurd hq (by decide +kernel)
    case «1049» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1050» =>
      exact absurd hq (by decide +kernel)
    case «1051» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1052» =>
      exact absurd hq (by decide +kernel)
    case «1053» =>
      exact absurd hq (by decide +kernel)
    case «1054» =>
      exact absurd hq (by decide +kernel)
    case «1055» =>
      exact absurd hq (by decide +kernel)
    case «1056» =>
      exact absurd hq (by decide +kernel)
    case «1057» =>
      exact absurd hq (by decide +kernel)
    case «1058» =>
      exact absurd hq (by decide +kernel)
    case «1059» =>
      exact absurd hq (by decide +kernel)
    case «1060» =>
      exact absurd hq (by decide +kernel)
    case «1061» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1062» =>
      exact absurd hq (by decide +kernel)
    case «1063» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1064» =>
      exact absurd hq (by decide +kernel)
    case «1065» =>
      exact absurd hq (by decide +kernel)
    case «1066» =>
      exact absurd hq (by decide +kernel)
    case «1067» =>
      exact absurd hq (by decide +kernel)
    case «1068» =>
      exact absurd hq (by decide +kernel)
    case «1069» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1070» =>
      exact absurd hq (by decide +kernel)
    case «1071» =>
      exact absurd hq (by decide +kernel)
    case «1072» =>
      exact absurd hq (by decide +kernel)
    case «1073» =>
      exact absurd hq (by decide +kernel)
    case «1074» =>
      exact absurd hq (by decide +kernel)
    case «1075» =>
      exact absurd hq (by decide +kernel)
    case «1076» =>
      exact absurd hq (by decide +kernel)
    case «1077» =>
      exact absurd hq (by decide +kernel)
    case «1078» =>
      exact absurd hq (by decide +kernel)
    case «1079» =>
      exact absurd hq (by decide +kernel)
    case «1080» =>
      exact absurd hq (by decide +kernel)
    case «1081» =>
      exact absurd hq (by decide +kernel)
    case «1082» =>
      exact absurd hq (by decide +kernel)
    case «1083» =>
      exact absurd hq (by decide +kernel)
    case «1084» =>
      exact absurd hq (by decide +kernel)
    case «1085» =>
      exact absurd hq (by decide +kernel)
    case «1086» =>
      exact absurd hq (by decide +kernel)
    case «1087» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1088» =>
      exact absurd hq (by decide +kernel)
    case «1089» =>
      exact absurd hq (by decide +kernel)
    case «1090» =>
      exact absurd hq (by decide +kernel)
    case «1091» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1092» =>
      exact absurd hq (by decide +kernel)
    case «1093» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1094» =>
      exact absurd hq (by decide +kernel)
    case «1095» =>
      exact absurd hq (by decide +kernel)
    case «1096» =>
      exact absurd hq (by decide +kernel)
    case «1097» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1098» =>
      exact absurd hq (by decide +kernel)
    case «1099» =>
      exact absurd hq (by decide +kernel)
    case «1100» =>
      exact absurd hq (by decide +kernel)
    case «1101» =>
      exact absurd hq (by decide +kernel)
    case «1102» =>
      exact absurd hq (by decide +kernel)
    case «1103» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1104» =>
      exact absurd hq (by decide +kernel)
    case «1105» =>
      exact absurd hq (by decide +kernel)
    case «1106» =>
      exact absurd hq (by decide +kernel)
    case «1107» =>
      exact absurd hq (by decide +kernel)
    case «1108» =>
      exact absurd hq (by decide +kernel)
    case «1109» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1110» =>
      exact absurd hq (by decide +kernel)
    case «1111» =>
      exact absurd hq (by decide +kernel)
    case «1112» =>
      exact absurd hq (by decide +kernel)
    case «1113» =>
      exact absurd hq (by decide +kernel)
    case «1114» =>
      exact absurd hq (by decide +kernel)
    case «1115» =>
      exact absurd hq (by decide +kernel)
    case «1116» =>
      exact absurd hq (by decide +kernel)
    case «1117» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1118» =>
      exact absurd hq (by decide +kernel)
    case «1119» =>
      exact absurd hq (by decide +kernel)
    case «1120» =>
      exact absurd hq (by decide +kernel)
    case «1121» =>
      exact absurd hq (by decide +kernel)
    case «1122» =>
      exact absurd hq (by decide +kernel)
    case «1123» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1124» =>
      exact absurd hq (by decide +kernel)
    case «1125» =>
      exact absurd hq (by decide +kernel)
    case «1126» =>
      exact absurd hq (by decide +kernel)
    case «1127» =>
      exact absurd hq (by decide +kernel)
    case «1128» =>
      exact absurd hq (by decide +kernel)
    case «1129» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1130» =>
      exact absurd hq (by decide +kernel)
    case «1131» =>
      exact absurd hq (by decide +kernel)
    case «1132» =>
      exact absurd hq (by decide +kernel)
    case «1133» =>
      exact absurd hq (by decide +kernel)
    case «1134» =>
      exact absurd hq (by decide +kernel)
    case «1135» =>
      exact absurd hq (by decide +kernel)
    case «1136» =>
      exact absurd hq (by decide +kernel)
    case «1137» =>
      exact absurd hq (by decide +kernel)
    case «1138» =>
      exact absurd hq (by decide +kernel)
    case «1139» =>
      exact absurd hq (by decide +kernel)
    case «1140» =>
      exact absurd hq (by decide +kernel)
    case «1141» =>
      exact absurd hq (by decide +kernel)
    case «1142» =>
      exact absurd hq (by decide +kernel)
    case «1143» =>
      exact absurd hq (by decide +kernel)
    case «1144» =>
      exact absurd hq (by decide +kernel)
    case «1145» =>
      exact absurd hq (by decide +kernel)
    case «1146» =>
      exact absurd hq (by decide +kernel)
    case «1147» =>
      exact absurd hq (by decide +kernel)
    case «1148» =>
      exact absurd hq (by decide +kernel)
    case «1149» =>
      exact absurd hq (by decide +kernel)
    case «1150» =>
      exact absurd hq (by decide +kernel)
    case «1151» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1152» =>
      exact absurd hq (by decide +kernel)
    case «1153» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1154» =>
      exact absurd hq (by decide +kernel)
    case «1155» =>
      exact absurd hq (by decide +kernel)
    case «1156» =>
      exact absurd hq (by decide +kernel)
    case «1157» =>
      exact absurd hq (by decide +kernel)
    case «1158» =>
      exact absurd hq (by decide +kernel)
    case «1159» =>
      exact absurd hq (by decide +kernel)
    case «1160» =>
      exact absurd hq (by decide +kernel)
    case «1161» =>
      exact absurd hq (by decide +kernel)
    case «1162» =>
      exact absurd hq (by decide +kernel)
    case «1163» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1164» =>
      exact absurd hq (by decide +kernel)
    case «1165» =>
      exact absurd hq (by decide +kernel)
    case «1166» =>
      exact absurd hq (by decide +kernel)
    case «1167» =>
      exact absurd hq (by decide +kernel)
    case «1168» =>
      exact absurd hq (by decide +kernel)
    case «1169» =>
      exact absurd hq (by decide +kernel)
    case «1170» =>
      exact absurd hq (by decide +kernel)
    case «1171» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1172» =>
      exact absurd hq (by decide +kernel)
    case «1173» =>
      exact absurd hq (by decide +kernel)
    case «1174» =>
      exact absurd hq (by decide +kernel)
    case «1175» =>
      exact absurd hq (by decide +kernel)
    case «1176» =>
      exact absurd hq (by decide +kernel)
    case «1177» =>
      exact absurd hq (by decide +kernel)
    case «1178» =>
      exact absurd hq (by decide +kernel)
    case «1179» =>
      exact absurd hq (by decide +kernel)
    case «1180» =>
      exact absurd hq (by decide +kernel)
    case «1181» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1182» =>
      exact absurd hq (by decide +kernel)
    case «1183» =>
      exact absurd hq (by decide +kernel)
    case «1184» =>
      exact absurd hq (by decide +kernel)
    case «1185» =>
      exact absurd hq (by decide +kernel)
    case «1186» =>
      exact absurd hq (by decide +kernel)
    case «1187» =>
      exact absurd (by norm_num : 1187 % 7 = 4) hm4
    case «1188» =>
      exact absurd hq (by decide +kernel)
    case «1189» =>
      exact absurd hq (by decide +kernel)
    case «1190» =>
      exact absurd hq (by decide +kernel)
    case «1191» =>
      exact absurd hq (by decide +kernel)
    case «1192» =>
      exact absurd hq (by decide +kernel)
    case «1193» =>
      rw [hr'] at hr
      exact absurd hr (by decide +kernel)
    case «1194» =>
      exact absurd hq (by decide +kernel)
    case «1195» =>
      exact absurd hq (by decide +kernel)
    case «1196» =>
      exact absurd hq (by decide +kernel)
    case «1197» =>
      exact absurd hq (by decide +kernel)
    case «1198» =>
      exact absurd hq (by decide +kernel)
    case «1199» =>
      exact absurd hq (by decide +kernel)
    case «1200» =>
      exact absurd hq (by decide +kernel)
  rcases hcases with rfl | rfl | rfl | rfl
  · refine ⟨7, by norm_num, by norm_num, ?_⟩
    change ¬ ∃ y : ZMod 719, (((2 ^ 7 - 1 : ℕ) : ZMod 719)) = y * y
    decide +kernel
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    change ¬ ∃ y : ZMod 839, (((2 ^ 5 - 1 : ℕ) : ZMod 839)) = y * y
    decide +kernel
  · refine ⟨5, by norm_num, by norm_num, ?_⟩
    change ¬ ∃ y : ZMod 887, (((2 ^ 5 - 1 : ℕ) : ZMod 887)) = y * y
    decide +kernel
  · refine ⟨7, by norm_num, by norm_num, ?_⟩
    change ¬ ∃ y : ZMod 983, (((2 ^ 7 - 1 : ℕ) : ZMod 983)) = y * y
    decide +kernel
