import OMAStatements.S_arxiv_2611_27863

open OMA.S_arxiv_2611_27863 Filter Topology
noncomputable section

namespace Hierarchy

abbrev Base (d : ℕ) := Fin d → ZMod 2
abbrev Fiber (d : ℕ) := Fin (2*d+2) → ZMod 2
abbrev V (d : ℕ) := Base d × Fiber d
abbrev Size (d : ℕ) := Fintype.card (V d)

def index (d : ℕ) := Fintype.equivFin (V d)
def rank (d : ℕ) : Fiber d ≃ Fin (Fintype.card (Fiber d)) :=
  let f := Fintype.equivFin (Fiber d)
  f.trans (Equiv.swap (f 0) ⟨0, Fintype.card_pos⟩)


def proj : (d : ℕ) → Base d → ℝ
  | 0, _ => 1
  | d+1, x => (if x 0 = 0 then proj d (Fin.tail x) else 0) + (-1:ℝ)^(d+1)/2^(d+1)

def count {d : ℕ} (x : Base d) : ℕ := ⌊(1 + proj d x)*2^d⌋₊

def allowed {d : ℕ} (v : V d) : Prop :=
  v.1 = 0 ∨ v.2 = 0 ∨ (rank d v.2).val < count v.1

def graph (d : ℕ) : SimpleGraph (Fin (Size d)) where
  Adj i j := i ≠ j ∧ (allowed ((index d).symm i - (index d).symm j) ∨
                       allowed ((index d).symm j - (index d).symm i))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def origin (d : ℕ) := index d 0

theorem connected (d : ℕ) : (graph d).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨origin d, fun i => ?_⟩
  let z := index d (0, ((index d).symm i).2)
  apply SimpleGraph.Reachable.trans (v := z)
  · by_cases h : origin d = z
    · rw [h]
    apply SimpleGraph.Adj.reachable
    exact ⟨h, Or.inl (Or.inl (by simp [origin,z]))⟩
  · by_cases h : z = i
    · rw [h]
    apply SimpleGraph.Adj.reachable
    exact ⟨h, Or.inl (Or.inr (Or.inl (by simp [z])))⟩

theorem transitive (d : ℕ) (i j : Fin (Size d)) :
    ∃ e : graph d ≃g graph d, e i = j := by
  let a := (index d).symm j - (index d).symm i
  let e := (index d).symm.trans ((Equiv.addRight a).trans (index d))
  have h (k) : (index d).symm (e k) = (index d).symm k + a := by
    simp [e]
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩
  · intro u v
    change (graph d).Adj (e u) (e v) ↔ (graph d).Adj u v
    simp only [graph, ne_eq, e.injective.eq_iff, h, add_sub_add_right_eq_sub]
  · change e i = j
    apply (index d).symm.injective
    rw [h]
    dsimp [a]
    abel

def energy (d : ℕ) : ℝ := (2:ℝ)^(2*d) - 2^d
def pin (d : ℕ) : ℝ := 1 / 2^d
def scale (d : ℕ) : ℝ := Real.sqrt ((2:ℝ)^(2*d+2) / pin d)

def A (d : ℕ) (t : ℝ) : ℝ :=
  scale d * andersonMoment (energyMatrix (graph d) (energy d) t) (pin d) (1/2) (origin d)

def S (d : ℕ) (r t : ℝ) : ℝ :=
  let W := conductance (energyMatrix (graph d) (energy d) t) (pin d)
  scale d * sigmaMoment W (pinning W (pin d)) r (1/2) (origin d)

theorem compare (h : type_of% @OMA.S_arxiv_2611_27863.main) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ onePointIntegral (1/2) r = onePointTarget (1/2) ∧
      ∀ (d : ℕ) (t : ℝ), 0 < t → S d r t ≤ A d t := by
  obtain ⟨r,hr,hu,he,hg⟩ := h (1/2) (by norm_num) le_rfl
  refine ⟨r,hr,hu,he,fun d t ht => ?_⟩
  exact mul_le_mul_of_nonneg_left
    (hg _ (graph d) (connected d) (transitive d) (energy d) t (pin d) ht
      (by unfold pin; positivity) (origin d)).1 (Real.sqrt_nonneg _)

theorem disproof_of_rates
    (upper : ∃ C : ℝ, ∀ᶠ d : ℕ in atTop, Odd d → ∀ᶠ t : ℝ in 𝓝[>] 0,
      A d t ≤ C * (d:ℝ)^2 * (1.240:ℝ)^d)
    (lower : ∀ r : ℝ, 0 < r → r < 1 → onePointIntegral (1/2) r = onePointTarget (1/2) →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, Odd d → ∀ᶠ t : ℝ in 𝓝[>] 0,
        c * (1.242:ℝ)^d ≤ S d r t) :
    ¬ (type_of% @OMA.S_arxiv_2611_27863.main) := by
  intro h
  obtain ⟨r,hr,hu,he,hg⟩ := compare h
  obtain ⟨C,hC⟩ := upper
  obtain ⟨c,hc,hL⟩ := lower r hr hu he
  have ht : Tendsto (fun d : ℕ => C * ((d:ℝ)^2 * (1.240/1.242:ℝ)^d)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2
      (show (0:ℝ) ≤ 1.240/1.242 by norm_num) (by norm_num)).const_mul C
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hC.and hL).and (ht.eventually (gt_mem_nhds hc)))
  let d := 2*N+1
  have ho : Odd d := ⟨N,rfl⟩
  obtain ⟨⟨hu',hl'⟩,hlt⟩ := hN d (by unfold d; omega)
  obtain ⟨t,⟨ht1,ht2⟩,ht3⟩ := (((hu' ho).and (hl' ho)).and self_mem_nhdsWithin).exists
  have hle := ht2.trans ((hg d t ht3).trans ht1)
  change C * ((d:ℝ)^2 * (1.240/1.242:ℝ)^d) < c at hlt
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity),
    ← mul_assoc] at hlt
  exact (not_lt_of_ge hle) hlt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem rational_step (x : ℝ) (hx : 0 ≤ x) :
  2 * 1.235 * 2.312 / 1.312 / (4*x^2 + 2.312^2) +
  2 * 3.405 * 5.097 / 4.097 / (4*x^2 + 5.097^2) +
  2 * 21.03 * 19.82 / 18.82 / (4*x^2 + 19.82^2) -
  2 * 0.0135 * 1.4273 / 0.4273 / (4*x^2 + 1.4273^2) +
  2.014 * ((73+2*x)^2 - 2*x*73) / ((73+2*x)*(4*x^2+73^2)) ≤
  1.24 * (1.235*x/(1+1.312^2*x^2) + 3.405*x/(1+4.097^2*x^2) +
    21.03*x/(1+18.82^2*x^2) - 0.0135*x/(1+0.4273^2*x^2) +
    (1+72*x)/(1+72*x+(72*x)^2)) := by
  have cert : 0 ≤ (3144996005900945417272659477548117961756845050781250000000000000000) + (28576511087740118309338899987470036599652282984065781250000000000000000) * x^1 + (-3668251055973762701183111978114610360047479703533960691677460937500000000) * x^2 + (149344301311377687766657115040246243551798628014224986098556203125000000000) * x^3 + (-1969668168556006422975070583611667776264380788766490597890026765710117187500) * x^4 + (12196093867605563985776605720141434931594911428463041725309155128464687500000) * x^5 + (-41503287379482059047644088080996627527503411046898951692075031758717055051875) * x^6 + (92462467436458145742083713587106996935195282297112687360624180206723181344500) * x^7 + (-153349775878140285435808856738470713412032173220146390540039550346247185641112) * x^8 + (199071671922953707820111561928033244676086092559940503025128904132440147044248) * x^9 + (-191918381050621371073954111936594757447735003054615895612113360362815398139296) * x^10 + (139899645731190996854860425162273535966031923205152520273812074335215006600224) * x^11 + (-76125021740888821940653401664246631105367626678928901854350610034235321291968) * x^12 + (31375881462265429561833479745403434073577091925229288546154878247815885440000) * x^13 + (-9935018141356171118343475908477218555015691005619926121150724667089873280000) * x^14 + (2277146552345563733391455158055021182032943362787723400409287124880000000000) * x^15 + (-282553333548150530487392081295827970403319337743083878578688012160000000000) * x^16 + (14923806768240089051623865744621529307472845143402375877440000000000000000) * x^17 + (-134065205728256644760338920861919515478738461856150330880000000000000000) * x^18 + (-3838791343556321966037770639582031146508252544000000000000000000000000) * x^19 + (54530284830535100833750032400552760681997312000000000000000000000000) * x^20 := by
    have e : ((3144996005900945417272659477548117961756845050781250000000000000000) + (28576511087740118309338899987470036599652282984065781250000000000000000) * x^1 + (-3668251055973762701183111978114610360047479703533960691677460937500000000) * x^2 + (149344301311377687766657115040246243551798628014224986098556203125000000000) * x^3 + (-1969668168556006422975070583611667776264380788766490597890026765710117187500) * x^4 + (12196093867605563985776605720141434931594911428463041725309155128464687500000) * x^5 + (-41503287379482059047644088080996627527503411046898951692075031758717055051875) * x^6 + (92462467436458145742083713587106996935195282297112687360624180206723181344500) * x^7 + (-153349775878140285435808856738470713412032173220146390540039550346247185641112) * x^8 + (199071671922953707820111561928033244676086092559940503025128904132440147044248) * x^9 + (-191918381050621371073954111936594757447735003054615895612113360362815398139296) * x^10 + (139899645731190996854860425162273535966031923205152520273812074335215006600224) * x^11 + (-76125021740888821940653401664246631105367626678928901854350610034235321291968) * x^12 + (31375881462265429561833479745403434073577091925229288546154878247815885440000) * x^13 + (-9935018141356171118343475908477218555015691005619926121150724667089873280000) * x^14 + (2277146552345563733391455158055021182032943362787723400409287124880000000000) * x^15 + (-282553333548150530487392081295827970403319337743083878578688012160000000000) * x^16 + (14923806768240089051623865744621529307472845143402375877440000000000000000) * x^17 + (-134065205728256644760338920861919515478738461856150330880000000000000000) * x^18 + (-3838791343556321966037770639582031146508252544000000000000000000000000) * x^19 + (54530284830535100833750032400552760681997312000000000000000000000000) * x^20) * 1000000000000000000000000000000 = ((1773404791901974761272912417935385834203586177176) + (-1299651785903854691629145421823359649010625062673525) * x^1 + (69222718301734265529296681783495372941445158713313555) * x^2 + (-694541377030057131973316071622153750007791980302953174) * x^3 + (2412609868675746196060876833110916335738939403642949093) * x^4 + (-3404068387276497468375857387079167095152146211592163815) * x^5 + (2028840903224785888593149707431516089900142100510457388) * x^6 + (-497869629832390551444904789951841242485201094306787286) * x^7 + (44908797901753429803850494766449173826678538186978795) * x^8 + (-1168828168935663908515841345347882446319658221396396) * x^9 + (7384460263321554486452279686822142757338883072065) * x^10)^2 + x * ((182170602639783427873476552043929605299277751305546) + (-15378072916563593928026011542089236777203308946358630) * x^1 + (261440205632093881253350801019786049662117005344005520) * x^2 + (-1466868827121648836714979893993589889618396168701110750) * x^3 + (3208927176499418730988928891000043202604238388766407000) * x^4 + (-2936899859896351504876412527827764084916104715720669181) * x^5 + (1134276081190361545157857704108424091515700660422118811) * x^6 + (-172992728818583241544648251176182573221549963839249795) * x^7 + (9336608893857141994475954572681665112209045817074254) * x^8 + (-115859997243683396050469018850409585239232613132565) * x^9)^2 + (31449960059009454172726594775481179617568450194257010476883937476402917263618894862336665024 + x * (31449960059009454172726594775481179617568499784879173579286198481865384872757376222338572684 + x * (31449960059009454172726594775481179617571138701619288006688040268668544638587060913167156975 + x * (31449960059009454172726594775481179617452136044622084508721284801758314010588590689198671258 + x * (31449960059009454172726594775481179618331693418234804372162202925828804326566097375220936739 + x * (31449960059009454172726594775481179616308160455942452850372513522449604994291435704135386270 + x * (31449960059009454172726594775481179617235596632877780647721806514552719802678724406660921820 + x * (31449960059009454172726594775481179619855505353070223415865427046845000552525589008468382914 + x * (31449960059009454172726594775481179613430056262519077446763058429119428529367359223840281151 + x * (31449960059009454172726594775481179624059955895227915918553376471443314140827286145950230208 + x * (31449960059009454172726594775481179613721963579534649466526611349229134207714804728182857269 + x * (31449960059009454172726594775481179613702220448856846429069050026066769679345636067085944785 + x * (31449960059009454172726594775481179627438001948292650915765235332215595306127035933257371630 + x * (31449960059009454172726594775481179607722539771179812989678041554720112950313584526439157051 + x * (31449960059009454172726594775481179621774141832000506849081386478411871907561062578654013152 + x * (31449960059009454172726594775481179618644843152185728422277753883417329629633084401477519443 + x * (31449960059009454172726594775481179615968415943499593215066074298015978820899258116855889313 + x * (31449960059009454172726594775481179618019830074265033070111157757005124323517100273492571954 + x * (31449960059009454172726594775481179617526752146415876596080766369464097528723386010915450854 + x * (31449960059009454172726594775481179617569521591520328079790877250166450799457321478935076255 + x * (31449960059009454172726594775481179617568443894212757348756526671281368860697057788016635775))))))))))))))))))))) := by ring
    apply nonneg_of_mul_nonneg_left _ (by norm_num : (0:ℝ) < 1000000000000000000000000000000)
    rw [e]
    positivity
  field_simp
  linarith only [cert]
open MeasureTheory Real
def D (a x : ℝ) := (x^2 + a^2)⁻¹

lemma D_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < D a x := by
  unfold D
  positivity

lemma D_le {a : ℝ} (ha : 0 < a) (x : ℝ) : D a x ≤ (a^2)⁻¹ := by
  exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left (sq_nonneg x)) |>.trans_eq (one_div _)
    |>.trans' (one_div _).symm.le

lemma int_D {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ x : ℝ, D a (x-y) = π / a := by
  have h := ProbabilityTheory.integral_cauchyPDFReal_eq_one y
    (γ := ⟨a,ha.le⟩) (by exact ne_of_gt (show 0 < (⟨a,ha.le⟩ : NNReal) from ha))
  change (∫ x : ℝ, π⁻¹ * a * D a (x-y)) = 1 at h
  rw [integral_const_mul] at h
  field_simp at h ⊢
  linarith

lemma intD {a : ℝ} (ha : 0 < a) (y : ℝ) : Integrable (fun x => D a (x-y)) := by
  apply Integrable.of_integral_ne_zero
  rw [int_D ha]; positivity

lemma intDD {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Integrable (fun x => D a x * D 1 (x-y)) := by
  refine ((intD (by norm_num : (0:ℝ)<1) y).const_mul ((a^2)⁻¹)).mono' ?_ ?_
  · unfold D; fun_prop
  · filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (D_pos ha _).le (D_pos one_pos _).le)]
    exact mul_le_mul_of_nonneg_right (D_le ha x) (D_pos one_pos _).le

lemma loglim {a y : ℝ} {l : Filter ℝ} (hl : Tendsto (fun x => x⁻¹) l (𝓝 0))
    (hn : ∀ᶠ x in l, x ≠ 0) :
    Tendsto (fun x => y * log ((x^2+a^2)/((x-y)^2+1))) l (𝓝 0) := by
  let f := fun t : ℝ => y * log ((1+(a*t)^2)/((1-y*t)^2+t^2))
  have h : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := norm_num)
  have g : Tendsto (fun x => f (x⁻¹)) l (𝓝 0) := by
    simpa [f, Function.comp_def] using h.tendsto.comp hl
  refine g.congr' ?_
  filter_upwards [hn] with x hx
  unfold f
  congr 2
  have h1 : (1 - y*x⁻¹)^2 + (x⁻¹)^2 ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 1200000 in
lemma convolution {a y : ℝ} (ha : 0 < a) (hy : y ≠ 0) :
    ∫ x, D a x * D 1 (x-y) = π * (a+1) / a / (y^2+(a+1)^2) := by
  let K := ((a-1)^2+y^2)*((a+1)^2+y^2)
  let U := y^2+1-a^2
  let V := y^2+a^2-1
  let g := fun x => K * (D a x * D 1 (x-y)) - U * D a x - V * D 1 (x-y)
  have i : Integrable (D a) := by simpa using intD ha 0
  have j := intD (by norm_num : (0:ℝ)<1) y
  have ig : Integrable g := (((intDD ha y).const_mul K).sub (i.const_mul U)).sub (j.const_mul V)
  have deriv (x : ℝ) : HasDerivAt (fun z => y * log ((z^2+a^2)/((z-y)^2+1))) (g x) x := by
    have h := (((((hasDerivAt_id' x).pow 2).add_const (a^2)).div
      ((((hasDerivAt_id' x).sub_const y).pow 2).add_const 1) (show (x-y)^2 + 1 ≠ 0 by positivity)).log
      (show (x^2+a^2)/((x-y)^2+1) ≠ 0 by positivity)).const_mul y
    convert h using 1 <;> try rfl
    simp only [g, D, K, U, V, one_pow, Pi.div_apply, Pi.pow_apply]
    field_simp
    ring
  have e := integral_of_hasDerivAt_of_tendsto deriv ig
    (loglim tendsto_inv_atBot_zero (eventually_ne_atBot 0))
    (loglim tendsto_inv_atTop_zero (eventually_ne_atTop 0))
  unfold g at e
  have h0 : ∫ x, D a x = π/a := by simpa using int_D ha 0
  have i1 : Integrable (fun x => K * (D a x * D 1 (x-y)) - U * D a x) := ((intDD ha y).const_mul K).sub (i.const_mul U)
  rw [integral_sub i1 (j.const_mul V),
    integral_sub ((intDD ha y).const_mul K) (i.const_mul U),
    integral_const_mul, integral_const_mul, integral_const_mul, h0,
    int_D (by norm_num : (0:ℝ)<1)] at e
  have hk : 0 < K := by unfold K; positivity
  apply mul_left_cancel₀ hk.ne'
  rw [show K * (∫ x, D a x * D 1 (x-y)) = U*(π/a)+V*(π/1) by linarith]
  dsimp [K,U,V]
  field_simp
  ring

def trial (x : ℝ) :=
  1.235 * D 1.312 x + 3.405 * D 4.097 x + 21.03 * D 18.82 x -
  0.0135 * D 0.4273 x + √(D 72 x)

def Bnd (x : ℝ) := 1.007 * ((73+2*x)^2 - 2*x*73) / ((73+2*x)*(4*x^2+73^2))

lemma bnd_sq (x : ℝ) (hx : 0 ≤ x) :
    0 < Bnd x ∧ 73/72/(4*x^2+73^2) ≤ Bnd x ^ 2 := by
  have h : 0 < (73+2*x)^2 - 2*x*73 := by nlinarith
  unfold Bnd
  constructor
  · positivity
  · field_simp
    ring_nf
    linarith [show 0 ≤ x^4 by positivity, show 0 ≤ x^3 by positivity, sq_nonneg x]

lemma tailD (y : ℝ) : Integrable (fun x => √(D 72 x) * D 1 (x-y)) := by
  refine (intD (by norm_num : (0:ℝ)<1) y).mono' ?_ ?_
  · unfold D; fun_prop
  · filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sqrt_nonneg _) (D_pos one_pos _).le)]
    exact mul_le_of_le_one_left (D_pos one_pos _).le
      (Real.sqrt_le_one.mpr ((D_le (by norm_num : (0:ℝ)<72) x).trans (by norm_num)))

lemma tail_est (y : ℝ) (hy : y ≠ 0) :
    ∫ x, √(D 72 x) * D 1 (x-2*y) ≤ π * Bnd |y| := by
  obtain ⟨hb,hbb⟩ := bnd_sq |y| (abs_nonneg _)
  rw [sq_abs] at hbb
  let b := Bnd |y|
  have hn : 2*y ≠ 0 := by positivity
  have iv := intDD (by norm_num : (0:ℝ)<72) (2*y)
  have iw := intD (by norm_num : (0:ℝ)<1) (2*y)
  have iu := tailD (2*y)
  have e : ∫ x, 2*b * (√(D 72 x) * D 1 (x-2*y)) ≤
      ∫ x, D 72 x * D 1 (x-2*y) + b^2 * D 1 (x-2*y) := by
    apply integral_mono (iu.const_mul _) (iv.add (iw.const_mul _))
    intro x
    have t := Real.sq_sqrt (D_pos (by norm_num : (0:ℝ)<72) x).le
    have s : 2*b*√(D 72 x) ≤ D 72 x + b^2 := by nlinarith [sq_nonneg (b-√(D 72 x))]
    dsimp only [Pi.add_apply]
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right s (D_pos one_pos _).le
  rw [integral_const_mul, integral_add iv (iw.const_mul _), integral_const_mul,
    convolution (by norm_num) hn, int_D one_pos] at e
  apply le_of_mul_le_mul_left _ (show 0 < 2*b by positivity)
  change 73/72/(4*y^2+73^2) ≤ b^2 at hbb
  rw [show (2*y)^2 = 4*y^2 by ring] at e
  change _ ≤ 2 * b * (π * b)
  norm_num at e hbb
  linear_combination e + π * hbb

lemma tail_recip (x : ℝ) (hx : 0 < x) :
    (1+72*x)/(1+72*x+(72*x)^2) ≤ √(D 72 (1/x)) / x := by
  rw [le_div_iff₀ hx, Real.le_sqrt (by positivity) (D_pos (by norm_num) _).le]
  unfold D
  field_simp
  nlinarith [show 0 ≤ x^4 by positivity]

lemma recipD {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    D a (1/x) / x = x / (1+a^2*x^2) := by
  unfold D
  field_simp

lemma trial_even (y : ℝ) : trial |y| = trial y := by simp only [trial, D, sq_abs]

lemma trial_conv {a y : ℝ} (ha : 0 < a) (hy : y ≠ 0) (b : ℝ) :
    2 * b * (∫ x, D a x * D 1 (x-2*y)) =
    π * (2 * b * (a+1) / a / (4*|y|^2+(a+1)^2)) := by
  rw [convolution ha (by positivity), sq_abs, show (2*y)^2 = 4*y^2 by ring]
  ring

set_option maxHeartbeats 1500000 in
theorem trial_step (y : ℝ) (hy : y ≠ 0) :
    2 * (∫ x, trial x * D 1 (x-2*y)) ≤ π * 1.24 * (trial (-1/y) / |y|) := by
  have h1 := (intDD (by norm_num : (0:ℝ)<1.312) (2*y)).const_mul (1.235:ℝ)
  have h2 := (intDD (by norm_num : (0:ℝ)<4.097) (2*y)).const_mul (3.405:ℝ)
  have h3 := (intDD (by norm_num : (0:ℝ)<18.82) (2*y)).const_mul (21.03:ℝ)
  have h4 := (intDD (by norm_num : (0:ℝ)<0.4273) (2*y)).const_mul (0.0135:ℝ)
  have h5 := tailD (2*y)
  have he : trial (-1/y) = trial (1/|y|) := by
    rw [← trial_even (-1/y), abs_div, abs_neg, abs_one]
  rw [he]
  conv_lhs =>
    arg 2
    arg 2
    ext
    simp only [trial, add_mul, sub_mul, mul_assoc]
  rw [integral_add (((h1.fun_add h2).fun_add h3).sub' h4) h5,
    integral_sub ((h1.fun_add h2).fun_add h3) h4,
    integral_add (h1.fun_add h2) h3, integral_add h1 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have hx := abs_pos.mpr hy
  have t := mul_le_mul_of_nonneg_left (rational_step |y| hx.le) pi_pos.le
  have u := mul_le_mul_of_nonneg_left (tail_recip |y| hx)
    (show 0 ≤ π * 1.24 by positivity)
  have v := tail_est y hy
  unfold Bnd at v
  have e1 := trial_conv (by norm_num : (0:ℝ)<1.312) hy 1.235
  have e2 := trial_conv (by norm_num : (0:ℝ)<4.097) hy 3.405
  have e3 := trial_conv (by norm_num : (0:ℝ)<18.82) hy 21.03
  have e4 := trial_conv (by norm_num : (0:ℝ)<0.4273) hy 0.0135
  unfold trial
  simp only [add_div, sub_div, mul_div_assoc, recipD (by norm_num : (0:ℝ)<1.312) hx,
    recipD (by norm_num : (0:ℝ)<4.097) hx, recipD (by norm_num : (0:ℝ)<18.82) hx,
    recipD (by norm_num : (0:ℝ)<0.4273) hx]
  norm_num at e1 e2 e3 e4 t u v ⊢
  linear_combination t + u + 2*v + e1 + e2 + e3 - e4
namespace Bounds

def prec : ℕ := 1000000000000
def lowSq : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a => lowSq n (a^2 / prec)
def highSq : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a => highSq n (a^2 / prec + 1)

def lo (x d : ℕ) := lowSq 16 (prec - (x*prec/(d*65536)+1))
def hi (x d : ℕ) := highSq 16 (prec^2 / (prec + x*prec/(d*65536))+1)

def hiP (x a z : ℕ) := z * hi (x*(a^2-1000000)) 2000000000000
def loQ (x a z : ℕ) :=
  z*(a+1000)*lo ((72000+x)*((a+1000)^2-4000000)) 8000000000000/(2*a)

def Pmax (x : ℕ) := hiP x 1133 1000 + hiP x 2348 1138 + hiP x 4976 2184 + hiP x 10215 4420
def Qmin (x : ℕ) := loQ x 1133 1000 + loQ x 2348 1138 + loQ x 4976 2184 + loQ x 10215 4420
def nextX (x : ℕ) := x+60+x/300
def run : ℕ → ℕ → ℕ → Bool
  | 0, x, _ => decide (6000000 ≤ x)
  | n+1, x, m =>
    let y := nextX x
    let s := max m (y * Pmax x ^ 2)
    decide (1242^2*s ≤ 1000^2 * (x+72000) * Qmin y ^ 2) && run n y s

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem cert : run 1800 0 0 = true := by decide +kernel

lemma div_up (a : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ) / b ≤ ↑(a / b + 1) := by
  rw [div_le_iff₀ (by positivity : 0 < (b:ℝ)), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem prec_pos : 0 < (prec:ℝ) := by norm_num [prec]

lemma lowSq_le (n a : ℕ) (t : ℝ) (ha : (a:ℝ) ≤ prec * exp t) :
    (lowSq n a : ℝ) ≤ prec * exp ((2:ℝ)^n*t) := by
  induction n generalizing a t with
  | zero => simpa [lowSq] using ha
  | succ n ih =>
    rw [lowSq, pow_succ (2:ℝ) n, mul_assoc]
    apply ih
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    rw [Nat.cast_pow, div_le_iff₀ prec_pos, two_mul, exp_add]
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (a:ℝ)) ha 2]

lemma le_highSq (n a : ℕ) (t : ℝ) (ha : (prec:ℝ) * exp t ≤ a) :
    (prec:ℝ) * exp ((2:ℝ)^n*t) ≤ highSq n a := by
  induction n generalizing a t with
  | zero => simpa [highSq] using ha
  | succ n ih =>
    rw [highSq, pow_succ (2:ℝ) n, mul_assoc]
    apply ih
    refine le_trans ?_ (div_up _ (by decide : 0 < prec))
    rw [Nat.cast_pow, le_div_iff₀ prec_pos, two_mul, exp_add]
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (prec:ℝ)*exp t) ha 2]

lemma lo_spec (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (lo a d : ℝ) ≤ prec * exp (-(a:ℝ)/d) := by
  have he : -(a:ℝ)/d = (2:ℝ)^16*(-(a:ℝ)/(d*65536)) := by ring
  rw [he]
  apply lowSq_le
  by_cases h : a * prec / (d*65536) + 1 ≤ prec
  · rw [Nat.cast_sub h]
    have hv := div_up (a*prec) (show 0 < d*65536 by positivity)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hv
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(a:ℝ)/(d*65536))) prec_pos.le
    linear_combination hv + ht
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero]
    positivity

lemma hi_spec (a d : ℕ) :
    (prec:ℝ) * exp (-(a:ℝ)/d) ≤ hi a d := by
  have he : -(a:ℝ)/d = (2:ℝ)^16*(-((a:ℝ)/(d*65536))) := by ring
  rw [he]
  apply le_highSq
  have hp := prec_pos
  have h : 0 < prec + a*prec/(d*65536) := Nat.add_pos_left (by decide : 0 < prec) _
  refine le_trans ?_ (div_up (prec^2) h)
  rw [exp_neg, Nat.cast_pow, Nat.cast_add, le_div_iff₀ (by positivity),
    mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have e := Nat.cast_div_le (α := ℝ) (m:=a*prec) (n:=d*65536)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at e
  linear_combination (prec:ℝ) * e + (prec:ℝ)^2 * Real.add_one_le_exp ((a:ℝ)/(d*65536))
def term (a z w : ℝ) := z * exp (-((a^2-1)/2) * w)
def P (w : ℝ) :=
  term 1.133 1000 w + term 2.348 1138 w + term 4.976 2184 w + term 10.215 4420 w
def adjTerm (a z w : ℝ) := term ((a+1)/2) (z*(a+1)/(2*a)) w
def Q (w : ℝ) :=
  adjTerm 1.133 1000 w + adjTerm 2.348 1138 w + adjTerm 4.976 2184 w + adjTerm 10.215 4420 w

lemma upperTerm {x a z : ℕ} (ha : 1000 ≤ a) {w : ℝ} (hw : (x:ℝ) ≤ 1000000*w) :
    (prec:ℝ) * term (a/1000 : ℝ) z w ≤ hiP x a z := by
  have haa : (1000000:ℕ) ≤ a^2 := by nlinarith
  have h := hi_spec (x*(a^2-1000000)) 2000000000000
  rw [Nat.cast_mul, Nat.cast_sub haa, Nat.cast_pow] at h
  unfold hiP term
  rw [Nat.cast_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h) (by positivity)
  apply mul_le_mul_of_nonneg_left _ prec_pos.le
  apply Real.exp_le_exp.mpr
  norm_num
  have h' : (1000000:ℝ) ≤ (a:ℝ)^2 := by exact_mod_cast haa
  linear_combination ((a:ℝ)^2-1000000)/2000000000000 * hw

lemma lowerTerm {x a z : ℕ} (ha : 1000 ≤ a) {w : ℝ} (hw : 1000000*w ≤ (x:ℝ)+72000) :
    (loQ x a z:ℝ) ≤ prec * adjTerm (a/1000 : ℝ) z w := by
  have ha0 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have haa : (4000000:ℕ) ≤ (a+1000)^2 :=
    Nat.pow_le_pow_left (show 2000 ≤ a+1000 by omega) 2
  have h := lo_spec ((72000+x)*((a+1000)^2-4000000)) (by decide : 0 < 8000000000000)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub haa, Nat.cast_pow, Nat.cast_add] at h
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add]
  have h' : (4000000:ℝ) ≤ ((a:ℝ)+1000)^2 := by exact_mod_cast haa
  unfold adjTerm term
  norm_num at h ⊢
  refine le_trans (b := (z:ℝ) * (a + 1000) *
    (prec * exp (-(((((a:ℝ)/1000+1)/2)^2-1)/2)*w)) / (2*a)) ?_ (by apply le_of_eq; ring)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
  apply mul_le_mul_of_nonneg_left _ prec_pos.le
  apply Real.exp_le_exp.mpr
  linear_combination (((a:ℝ)+1000)^2-4000000)/8000000000000 * hw

lemma p_est {x : ℕ} {w : ℝ} (hw : (x:ℝ) ≤ 1000000*w) :
    (prec:ℝ) * P w ≤ Pmax x := by
  unfold P Pmax
  simp only [mul_add, Nat.cast_add]
  have h := add_le_add (add_le_add (add_le_add
    (upperTerm (z:=1000) (by decide : 1000 ≤ 1133) hw)
    (upperTerm (z:=1138) (by decide : 1000 ≤ 2348) hw))
    (upperTerm (z:=2184) (by decide : 1000 ≤ 4976) hw))
    (upperTerm (z:=4420) (by decide : 1000 ≤ 10215) hw)
  norm_num at h ⊢
  exact h

lemma q_est {x : ℕ} {w : ℝ} (hw : 1000000*w ≤ (x:ℝ)+72000) :
    (Qmin x:ℝ) ≤ prec * Q w := by
  unfold Q Qmin
  simp only [mul_add, Nat.cast_add]
  have h := add_le_add (add_le_add (add_le_add
    (lowerTerm (z:=1000) (by decide : 1000 ≤ 1133) hw)
    (lowerTerm (z:=1138) (by decide : 1000 ≤ 2348) hw))
    (lowerTerm (z:=2184) (by decide : 1000 ≤ 4976) hw))
    (lowerTerm (z:=4420) (by decide : 1000 ≤ 10215) hw)
  norm_num at h ⊢
  exact h

lemma ppos (w : ℝ) : 0 < P w := by unfold P term; positivity
lemma qpos (w : ℝ) : 0 < Q w := by unfold Q adjTerm term; positivity

set_option maxHeartbeats 1000000 in
lemma run_le (n x m : ℕ) (hr : run n x m = true) (w t : ℝ)
    (hw : 0 ≤ w) (h : w+0.072 ≤ t)
    (hl : (x:ℝ)+72000 ≤ 1000000*t) (hu : t < 6)
    (hi : 1000000*w < x → 1000000*w*((prec:ℝ)*P w)^2 ≤ m) :
    1.242 * (√w * P w) ≤ √t * Q t := by
  induction n generalizing x m with
  | zero =>
    simp only [run, decide_eq_true_eq] at hr
    have h' : (6000000:ℝ) ≤ x := by exact_mod_cast hr
    linarith
  | succ n ih =>
    rw [run, Bool.and_eq_true, decide_eq_true_eq] at hr
    let y := nextX x
    let s := max m (y * Pmax x ^ 2)
    have top (hw' : 1000000*w < y) : 1000000*w*((prec:ℝ)*P w)^2 ≤ s := by
      rcases lt_or_ge (1000000*w) (x:ℝ) with h1 | h1
      · exact (hi h1).trans (Nat.cast_le.mpr (le_max_left ..))
      refine le_trans ?_ (Nat.cast_le.mpr (le_max_right m (y * Pmax x ^ 2)))
      rw [Nat.cast_mul, Nat.cast_pow]
      exact mul_le_mul hw'.le (pow_le_pow_left₀ (mul_nonneg prec_pos.le (ppos w).le)
        (p_est h1) 2) (sq_nonneg _) (by positivity)
    by_cases hy : (y:ℝ) + 72000 ≤ 1000000*t
    · exact ih y s hr.2 hy top
    have htop := top (by linarith)
    have hb : (1242:ℝ)^2 * s ≤ 1000^2 * ((x:ℝ)+72000) * (Qmin y:ℝ)^2 := by
      exact_mod_cast (show 1242^2 * s ≤ 1000^2 * (x+72000) * Qmin y ^ 2 from hr.1)
    have ht : 0 ≤ t := by linarith
    have hq := q_est (le_of_not_ge hy)
    have e := (mul_le_mul_of_nonneg_left htop (show (0:ℝ) ≤ 1242^2 by norm_num)).trans
      (hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity))
        (pow_le_pow_left₀ (by positivity) hq 2) (by positivity) (by positivity)))
    have hp := prec_pos
    have hQ := qpos t
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hw, Real.sq_sqrt ht]
    apply le_of_mul_le_mul_left _ (show 0 < (10:ℝ)^12*(prec:ℝ)^2 by positivity)
    linear_combination e

lemma step_small {w t : ℝ} (hw : 0 ≤ w) (h : w+0.072 ≤ t) (hu : t < 6) :
    1.242 * (√w * P w) ≤ √t * Q t :=
  run_le _ _ _ cert w t hw h (by norm_num; linarith) hu (by norm_num; intros; linarith)
lemma step_large {w t : ℝ} (h : w+0.072 ≤ t) (hu : 6 ≤ t) (hc : t ≤ w+0.7) :
    1.242 * (√w * P w) ≤ √t * Q t := by
  let u := -((1.133^2-1)/2)*w
  have h10 : (1000:ℝ) ≤ exp 10 := by
    have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (Real.add_one_le_exp 1) 10
    rw [← Real.exp_nat_mul] at l
    norm_num at l
    linarith
  have ha (v : ℝ) (hv : v + 10 ≤ u) : exp v ≤ exp u / 1000 := by
    rw [le_div_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left h10 (exp_pos v).le).trans
      (by rw [← exp_add]; exact Real.exp_le_exp.mpr hv)
  have hp : P w ≤ 1008 * exp u := by
    unfold P term
    have h1 := ha (-((2.348^2-1)/2)*w) (by unfold u; linarith)
    have h2 := ha (-((4.976^2-1)/2)*w) (by unfold u; linarith)
    have h3 := ha (-((10.215^2-1)/2)*w) (by unfold u; linarith)
    change 1000 * exp u + _ + _ + _ ≤ _
    linarith only [h1,h2,h3,exp_pos u]
  have hq : 1255 * exp u ≤ Q t := by
    let v := -((((1.133+1)/2)^2-1)/2)*t
    have hv : u + 0.337 ≤ v := by unfold u v; linarith
    have hv' := Real.exp_le_exp.mpr hv
    rw [exp_add] at hv'
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 0.337) (exp_pos u).le
    unfold Q
    have e : 1255 * exp u ≤ adjTerm 1.133 1000 t := by
      change _ ≤ 1000 * (1.133+1)/(2*1.133)*exp v
      linarith only [he,hv',exp_pos u]
    apply e.trans
    unfold adjTerm term
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  rw [mul_left_comm]
  apply mul_le_mul (Real.sqrt_le_sqrt (by linarith : w ≤ t)) _ (by have := ppos w; positivity) (sqrt_nonneg t)
  linarith only [hp, hq, exp_pos u]

theorem step {w c : ℝ} (hw : 0 ≤ w) (hc : 0.072 ≤ c) (hu : c ≤ 0.7) :
    1.242 * (√w * P w) ≤ √(w+c) * Q (w+c) := by
  rcases lt_or_ge (w+c) 6 with h | h
  · exact step_small hw (by linarith) h
  · exact step_large (by linarith) h (by linarith)

end Bounds

namespace Bounds
open Set

def rad (i : ℕ) := Nat.sqrt (10000000000 + 100000000 * i^2 / 11)
def upper (i : ℕ) := hi (i^2) 10000 * 100000 / (100000 + rad i) + 1
def acc : ℕ → ℕ
 | 0 => 0
 | n+1 => acc n + upper n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
lemma grid : acc 400 ≤ 32000000000000 := by decide +kernel

def integrand (r x : ℝ) := exp (-(x^2)) / (1 + √(1+x^2/r))

lemma point_bound {r : ℝ} (hr : 0 < r) (h : r ≤ 0.11) (i : ℕ) {x : ℝ}
    (hx : (i:ℝ)/100 ≤ x) : integrand r x ≤ (upper i:ℝ) / prec := by
  have hh := pow_le_pow_left₀ (by positivity) hx 2
  have h1 : (rad i:ℝ)^2 ≤ 10000000000 + 100000000 * (i:ℝ)^2 / 11 := by
    have e : (rad i:ℝ)^2 ≤ (↑(10000000000 + 100000000 * i^2 / 11 : ℕ):ℝ) := by
      exact_mod_cast Nat.sqrt_le' (10000000000 + 100000000 * i^2 / 11)
    refine e.trans ?_
    rw [Nat.cast_add]
    norm_num
    have hcast := Nat.cast_div_le (α:=ℝ) (m:=100000000 * i^2) (n:=11)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hcast
    exact hcast
  have h2 : (rad i:ℝ)/100000 ≤ √(1+x^2/r) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h3 := div_le_div_of_nonneg_left (sq_nonneg x) hr h
    linear_combination h1/10000000000 + (100/11)*hh + h3
  have h3 := hi_spec (i^2) 10000
  rw [Nat.cast_pow, Nat.cast_ofNat] at h3
  have h4 := (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -(x^2) ≤ -(i:ℝ)^2 / 10000 by linarith)) prec_pos.le).trans h3
  rw [le_div_iff₀ prec_pos]
  refine le_trans ?_ (div_up _ (show 0 < 100000+rad i by positivity))
  unfold integrand
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  calc
    _ = prec * exp (-(x^2)) / (1+√(1+x^2/r)) := by ring
    _ ≤ (hi (i^2) 10000:ℝ) / (1+(rad i:ℝ)/100000) := by gcongr
    _ = _ := by field_simp

lemma upperInt {r : ℝ} (hr : 0 < r) (h : r ≤ 0.11) :
    ∫ x in Ioi 0, integrand r x ≤ 0.321 := by
  by_cases hi : IntegrableOn (integrand r) (Ioi 0)
  swap
  · rw [integral_undef hi]; norm_num
  have bound (n : ℕ) : ∫ x in Ioc 0 (n/100:ℝ), integrand r x ≤ (acc n:ℝ) / prec / 100 := by
    induction n with
    | zero => simp [acc]
    | succ n ih =>
      have hn : 0 ≤ (n:ℝ)/100 := by positivity
      have h1 : (n:ℝ)/100 ≤ ((n+1:ℕ):ℝ)/100 := by push_cast; linarith
      have hs := hi.mono_set (show Ioc 0 ((n:ℝ)/100) ⊆ Ioi 0 from fun _ hx => hx.1)
      have ht := hi.mono_set (show Ioc ((n:ℝ)/100) ((n+1:ℕ)/100:ℝ) ⊆ Ioi 0 from
        fun _ hx => hn.trans_lt hx.1)
      have hd : Disjoint (Ioc 0 ((n:ℝ)/100)) (Ioc ((n:ℝ)/100) ((n+1:ℕ)/100:ℝ)) :=
        disjoint_left.mpr fun _ hu hv => (not_lt_of_ge hu.2) hv.1
      have hm := setIntegral_mono_on ht (integrableOn_const (measure_Ioc_lt_top (μ:=volume)).ne)
        measurableSet_Ioc (fun x hx => point_bound hr h n hx.1.le)
      rw [setIntegral_const, Real.volume_real_Ioc_of_le h1, smul_eq_mul] at hm
      rw [← Ioc_union_Ioc_eq_Ioc hn h1, setIntegral_union hd measurableSet_Ioc hs ht, acc, Nat.cast_add]
      push_cast at hm ⊢
      linear_combination ih + hm
  have h4 : (0:ℝ) ≤ 4 := by norm_num
  have ht := hi.mono_set (Ioi_subset_Ioi h4)
  have e : ∫ x in Ioi 4, integrand r x ≤ ∫ x in Ioi (4:ℝ), exp (-12)*exp (-x) := by
    apply setIntegral_mono_on ht ((integrableOn_exp_neg_Ioi 4).const_mul _) measurableSet_Ioi
    intro x hx
    have hx' : 4 < x := hx
    rw [← exp_add]
    exact (div_le_self (exp_pos _).le (le_add_of_nonneg_right (sqrt_nonneg _))).trans
      (exp_le_exp.mpr (by nlinarith))
  rw [integral_const_mul, integral_exp_neg_Ioi, ← exp_add, show (-12:ℝ) + -4 = -16 by ring,
    exp_neg] at e
  have hex : (4096:ℝ) ≤ exp 16 := by
    have l := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (Real.add_one_le_exp 1) 16
    rw [← Real.exp_nat_mul] at l
    norm_num at l
    linarith
  have htop := e.trans (one_div_le_one_div_of_le (show (0:ℝ)<4096 by norm_num) hex |>.trans'
    (one_div _).symm.le)
  have hm := bound 400
  have hn : (acc 400:ℝ) ≤ 32000000000000 := by exact_mod_cast grid
  simp only [Nat.cast_ofNat, show (400:ℝ)/100 = 4 by norm_num, prec] at hm
  rw [← Ioc_union_Ioi_eq_Ioi h4, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set (fun _ h => h.1)) ht]
  linarith
theorem onePointIntegral_eq_rescaled {p r : ℝ} (hr : 0 < r) :
    OMA.S_arxiv_2611_27863.onePointIntegral p r =
      1 / (2 * Real.sqrt Real.pi) *
        ∫ v in Ioi (0 : ℝ), Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (r * ((1 + v / r) ^ p - 1)) := by
  unfold OMA.S_arxiv_2611_27863.onePointIntegral
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun v : ℝ => Real.exp (-v) * v ^ (-(3 / 2 : ℝ)) * (r * ((1 + v / r) ^ p - 1))) 0 hr
  rw [mul_zero, smul_eq_mul] at hsub
  have hcongr : EqOn
      (fun u : ℝ => Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1))
      (fun u : ℝ => r ^ (1 / 2 : ℝ) *
        (Real.exp (-(r * u)) * (r * u) ^ (-(3 / 2 : ℝ)) * (r * ((1 + r * u / r) ^ p - 1)))) (Ioi 0) := by
    intro u hu
    have hu' : 0 < u := mem_Ioi.mp hu
    dsimp only
    rw [Real.mul_rpow hr.le hu'.le, mul_div_cancel_left₀ u hr.ne', show -r * u = -(r * u) by ring]
    have hpow : r ^ (1 / 2 : ℝ) * (r ^ (-(3 / 2 : ℝ)) * r) = 1 := by
      calc r ^ (1 / 2 : ℝ) * (r ^ (-(3 / 2 : ℝ)) * r)
          = (r ^ (1 / 2 : ℝ) * r ^ (-(3 / 2 : ℝ))) * r ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
        _ = r ^ (0 : ℝ) := by
            rw [← Real.rpow_add hr, ← Real.rpow_add hr]
            congr 1
            ring
        _ = 1 := Real.rpow_zero r
    calc Real.exp (-(r * u)) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)
        = (r ^ (1 / 2 : ℝ) * (r ^ (-(3 / 2 : ℝ)) * r)) *
            (Real.exp (-(r * u)) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)) := by rw [hpow, one_mul]
      _ = r ^ (1 / 2 : ℝ) * (Real.exp (-(r * u)) * (r ^ (-(3 / 2 : ℝ)) * u ^ (-(3 / 2 : ℝ))) *
            (r * ((1 + u) ^ p - 1))) := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, hsub, ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt r * (Real.sqrt r * r⁻¹) = 1 := by
    rw [← mul_assoc, Real.mul_self_sqrt hr.le, mul_inv_cancel₀ hr.ne']
  calc Real.sqrt r / (2 * Real.sqrt Real.pi) *
        (Real.sqrt r * (r⁻¹ * ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (-(3 / 2 : ℝ)) * (r * ((1 + x / r) ^ p - 1))))
      = (Real.sqrt r * (Real.sqrt r * r⁻¹)) *
          (1 / (2 * Real.sqrt Real.pi) *
            ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (-(3 / 2 : ℝ)) * (r * ((1 + x / r) ^ p - 1))) := by ring
    _ = 1 / (2 * Real.sqrt Real.pi) *
          ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ (-(3 / 2 : ℝ)) * (r * ((1 + x / r) ^ p - 1)) := by
        rw [hsq, one_mul]


lemma transform {r : ℝ} (hr : 0 < r) :
    onePointIntegral (1/2) r = (∫ x in Ioi 0, integrand r x) / √π := by
  rw [onePointIntegral_eq_rescaled hr, ← integral_comp_rpow_Ioi_of_pos (p:=2) (by norm_num)]
  suffices eq : (∫ x in Ioi (0:ℝ), ((2:ℝ)*x^((2:ℝ)-1)) •
      (exp (-(x^(2:ℝ))) * (x^(2:ℝ))^(-(3/2:ℝ)) *
        (r * ((1+x^(2:ℝ)/r)^(1/2:ℝ)-1)))) =
      ∫ x in Ioi (0:ℝ), 2 * integrand r x by
    rw [eq, integral_const_mul]; ring
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hp : 0 < x := hx
  have e : (x^(2:ℝ))^(-(3/2:ℝ)) = (x^3)⁻¹ := by
    rw [← Real.rpow_mul hp.le, show (2:ℝ) * -(3/2) = -(3:ℝ) by ring, Real.rpow_neg hp.le]
    norm_num
  dsimp only
  rw [e, show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one, smul_eq_mul,
    ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_ofNat]
  let a := √(1+x^2/r)
  have ha : 0 ≤ a := sqrt_nonneg _
  have h1 : (a-1)*(1+a) = x^2/r := by
    have hh : a^2 = 1+x^2/r := Real.sq_sqrt (by positivity)
    nlinarith
  change 2*x * (exp (-(x^2)) * (x^3)⁻¹ * (r*(a-1))) =
    2 * (exp (-(x^2))/(1+a))
  rw [show a-1 = x^2/r/(1+a) from (eq_div_iff (by positivity : 1+a ≠ 0)).2 h1]
  field_simp

theorem lower_r {r : ℝ} (hr : 0 < r)
    (he : onePointIntegral (1/2) r = onePointTarget (1/2)) : 0.11 < r := by
  by_contra! h
  rw [transform hr, onePointTarget, show (1:ℝ)/2+1/2 = 1 by ring, Real.Gamma_one,
    Real.Gamma_one_half_eq, Real.mul_self_sqrt pi_pos.le, div_eq_iff (by positivity)] at he
  have hi := upperInt hr h
  have hp : (3.14:ℝ) < π := by linarith [Real.pi_gt_d2]
  have hs : (1.77:ℝ) < √π := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hl : (0.1815:ℝ) < 1/2 - 1/π := by
    rw [lt_sub_comm, div_lt_iff₀ pi_pos]
    linarith
  have hh := mul_lt_mul_of_pos_left hs (by norm_num : (0:ℝ) < 0.1815)
  linarith [mul_lt_mul_of_pos_right hl (show 0 < √π by positivity)]

end Bounds

open Set
open scoped ENNReal

def gaussian (x : ℝ) := ENNReal.ofReal (exp (-(1/2)*x^2))

lemma gauss_val : ∫⁻ x, gaussian x = ENNReal.ofReal (√(2*π)) := by
  have h := integral_gaussian (1/2:ℝ)
  rw [show π / (1/2) = 2*π by ring] at h
  have hi := Integrable.of_integral_ne_zero (h.trans_ne (by positivity))
  unfold gaussian
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => (exp_pos _).le)), h]

lemma inv_pos_image (b : ℝ) (hb : 0 < b) :
    (fun x => b/x) '' Ioi (0:ℝ) = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact div_pos hb hz
  · intro hx
    exact ⟨b/x, div_pos hb hx, div_div_cancel₀ hb.ne'⟩

lemma gauss_inv {b : ℝ} (hb : 0 < b) :
    ∫⁻ x in Ioi 0, gaussian (x-b/x) =
    ∫⁻ x in Ioi 0, ENNReal.ofReal (b/x^2) * gaussian (x-b/x) := by
  have hd (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun z => b/z) (-b/x^2) (Ioi 0) x := by
    simpa using ((hasDerivAt_const x b).fun_div (hasDerivAt_id' x) (ne_of_gt (show 0 < x from hx))).hasDerivWithinAt (s:=Ioi 0)
  have inj : InjOn (fun x => b/x) (Ioi (0:ℝ)) := by
    intro x hx y hy he
    simpa [div_div_cancel₀ hb.ne'] using congrArg (fun z => b/z) he
  have e := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd inj
    (fun x => gaussian (x-b/x))
  rw [inv_pos_image _ hb] at e
  refine e.trans (setLIntegral_congr_fun measurableSet_Ioi ?_)
  intro x hx
  change 0 < x at hx
  dsimp
  rw [neg_div, abs_neg, abs_of_pos (by positivity : 0 < b/x^2), div_div_cancel₀ hb.ne',
    show b/x-x = -(x-b/x) by ring]
  simp only [gaussian, neg_sq]
lemma gauss_shift {b : ℝ} (hb : 0 ≤ b) :
    2 * (∫⁻ x in Ioi 0, gaussian (x-b/x)) = ENNReal.ofReal (√(2*π)) := by
  rcases hb.eq_or_lt with he|hb
  · subst b
    simp only [zero_div, sub_zero, gaussian]
    have h := integral_gaussian_Ioi (1/2:ℝ)
    rw [show π / (1/2) = 2*π by ring] at h
    have hi := Integrable.of_integral_ne_zero (h.trans_ne (by positivity))
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => (exp_pos _).le)), h,
      ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ (by norm_num)]
  have hd (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun z => z-b/z) (1 + b/x^2) (Ioi 0) x := by
    change 0 < x at hx
    simpa [neg_div] using! ((hasDerivAt_id' x).fun_sub ((hasDerivAt_const x b).fun_div
      (hasDerivAt_id' x) hx.ne')).hasDerivWithinAt (s:=Ioi 0)
  have hinj : StrictMonoOn (fun x => x-b/x) (Ioi (0:ℝ)) := by
    intro x hx y _ h
    dsimp
    linarith [div_le_div_of_nonneg_left hb.le (show 0 < x from hx) h.le]
  have hs : (fun x => x-b/x) '' Ioi (0:ℝ) = univ := by
    refine eq_univ_of_forall fun y => ?_
    have hs : |y| < √(y^2+4*b) := by
      rw [Real.lt_sqrt (abs_nonneg _), sq_abs]; linarith
    have hx : 0 < (y+√(y^2+4*b))/2 := by linarith [neg_le_abs y]
    refine ⟨_,hx,?_⟩
    dsimp
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hx.ne']
    nlinarith [Real.sq_sqrt (show 0 ≤ y^2+4*b by positivity)]
  have e := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj.injOn gaussian
  rw [hs, Measure.restrict_univ, gauss_val] at e
  rw [e, two_mul, gauss_inv hb]
  conv_lhs =>
    arg 1
    rw [← gauss_inv hb]
  rw [← lintegral_add_left (by unfold gaussian; fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  simp only [abs_of_pos (by positivity : 0 < 1+b/x^2), ENNReal.ofReal_add zero_le_one
    (by positivity : 0 ≤ b/x^2), ENNReal.ofReal_one, add_mul, one_mul]

def scl (b s : ℝ) : ℝ≥0∞ := ENNReal.ofReal (exp (-s/2 - b^2/(2*s)+b) / √s)

lemma scalar_weight {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ s in Ioi 0, scl b s = ENNReal.ofReal (√(2*π)) := by
  have hd (x : ℝ) (_ : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun z => z^2) (2*x) (Ioi 0) x := by
    simpa using! ((hasDerivAt_id' x).pow 2).hasDerivWithinAt (s:=Ioi 0)
  have hi : InjOn (fun z => z^2) (Ioi (0:ℝ)) := by
    intro x hx y hy e
    exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp e
  have hs : (fun z => z^2) '' Ioi (0:ℝ) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact pow_pos (show 0 < z from hz) 2
    · intro hx
      exact ⟨√x,Real.sqrt_pos.mpr hx,Real.sq_sqrt (le_of_lt hx)⟩
  have e := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi (scl b)
  rw [hs] at e
  rw [e, ← gauss_shift hb, ← lintegral_const_mul' _ _ (by simp)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  dsimp [scl, gaussian]
  rw [abs_of_pos (by positivity : 0 < 2*x), Real.sqrt_sq hx.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -(x^2)/2-b^2/(2*x^2)+b = -(1/2)*(x-b/x)^2 by field_simp; ring]
  field_simp

def levy (a x : ℝ) := ENNReal.ofReal (a * exp (-a^2/(2*x))/(x*√x))
def phi (a y t : ℝ) := y*a^2/(a^2+y*t^2)
def dphi (a y t : ℝ) := -(2*t*y^2*a^2)/(a^2+y*t^2)^2

lemma phi_image {a y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    phi a y '' Ioi 0 = Ioo 0 y := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change 0 < z at hz
    unfold phi
    exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr
      (by nlinarith [show 0 < y^2*z^2 by positivity])⟩
  · rintro ⟨hx,hxy⟩
    have ht : 0 < (y-x)*a^2/(x*y) := by have := sub_pos.mpr hxy; positivity
    refine ⟨√((y-x)*a^2/(x*y)), sqrt_pos.mpr ht, ?_⟩
    unfold phi
    rw [Real.sq_sqrt ht.le, div_eq_iff (by positivity)]
    field_simp
    ring

lemma phi_inj {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : InjOn (phi a y) (Ioi 0) := by
  intro t ht u hu he
  unfold phi at he
  have e := (div_eq_div_iff (by positivity) (by positivity)).mp he
  have e' : y^2*a^2*t^2 = y^2*a^2*u^2 := by linarith
  exact (sq_eq_sq₀ (le_of_lt ht) (le_of_lt hu)).mp (mul_left_cancel₀ (by positivity) e')

lemma phi_deriv {a y : ℝ} (ha : 0 < a) (hy : 0 < y) (t : ℝ) :
    HasDerivAt (phi a y) (dphi a y t) t := by
  have hd := (hasDerivAt_const t (y*a^2)).fun_div
    ((((hasDerivAt_id' t).pow 2).const_mul y).const_add (a^2))
    (show a^2+y*t^2 ≠ 0 by positivity)
  convert hd using 1 <;> try rfl
  simp [dphi]
  ring

set_option maxHeartbeats 1800000 in
lemma levy_pair {a b y t : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) (ht : 0 < t) :
    ENNReal.ofReal |dphi a y t| * (levy a (phi a y t) * levy b (y-phi a y t)) =
      ENNReal.ofReal (exp (-(a+b)^2/(2*y))/(y*√y)) *
        (ENNReal.ofReal b * (2 * gaussian (t-(a*b/y)/t)) +
         ENNReal.ofReal a * (2 * (ENNReal.ofReal ((a*b/y)/t^2) * gaussian (t-(a*b/y)/t)))) := by
  let x := phi a y t
  have he : y-x = y^2*t^2/(a^2+y*t^2) := by
    unfold x phi
    field_simp
    ring
  have hx : 0 < x := by unfold x phi; positivity
  have hk : 0 < y-x := by rw [he]; positivity
  have hq : √x * √(y-x) = √y * a * y * t / (a^2+y*t^2) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, sq_sqrt hx.le, sq_sqrt hk.le, div_pow, mul_pow, mul_pow, mul_pow, sq_sqrt hy.le]
    rw [he]
    unfold x phi
    field_simp
  have ee : -a^2/(2*x) + -b^2/(2*(y-x)) = -(a+b)^2/(2*y) + -(1/2)*(t-(a*b/y)/t)^2 := by
    rw [he]
    unfold x phi
    field_simp
    ring
  have hd : |dphi a y t| = 2*t*y^2*a^2/(a^2+y*t^2)^2 := by
    unfold dphi
    rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  unfold levy gaussian
  rw [hd]
  change ENNReal.ofReal _ * (ENNReal.ofReal (a*exp (-a^2/(2*x))/(x*√x)) *
      ENNReal.ofReal (b*exp (-b^2/(2*(y-x)))/((y-x)*√(y-x)))) = _
  rw [← ENNReal.ofReal_ofNat]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  congr 1
  rw [div_mul_div_comm, mul_mul_mul_comm a, ← exp_add, ee, exp_add,
    mul_mul_mul_comm x, hq, he]
  unfold x phi
  field_simp
  ring

lemma levy_conv {a b y : ℝ} (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    ∫⁻ x in Ioo 0 y, levy a x * levy b (y-x) =
      ENNReal.ofReal (√(2*π)) * levy (a+b) y := by
  have e := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun t _ => (phi_deriv ha hy t).hasDerivWithinAt) (phi_inj ha hy)
    (fun x => levy a x * levy b (y-x))
  rw [phi_image ha hy] at e
  refine e.trans ((setLIntegral_congr_fun measurableSet_Ioi
    (fun t ht => levy_pair ha hb hy (show 0 < t from ht))).trans ?_)
  have hp : 0 < a*b/y := by positivity
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by unfold gaussian; fun_prop),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by simp),
    ← gauss_inv hp, gauss_shift hp.le]
  rw [← add_mul, ← ENNReal.ofReal_add hb.le ha.le, add_comm b]
  unfold levy
  rw [show (a+b)*exp (-(a+b)^2/(2*y))/(y*√y) =
    (a+b)*(exp (-(a+b)^2/(2*y))/(y*√y)) by ring,
    ENNReal.ofReal_mul (by positivity)]
  ac_rfl

lemma levy_nonpos (a : ℝ) {x : ℝ} (hx : x ≤ 0) : levy a x = 0 := by
  simp [levy, Real.sqrt_eq_zero_of_nonpos hx]

lemma levy_conv_all {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    ∫⁻ x, levy a x * levy b (y-x) =
      ENNReal.ofReal (√(2*π)) * levy (a+b) y := by
  rcases le_or_gt y 0 with h|h
  · rw [levy_nonpos _ h, mul_zero, ← lintegral_zero (μ:=(volume : Measure ℝ))]
    apply lintegral_congr
    intro x
    by_cases hx : x ≤ 0
    · simp [levy_nonpos a hx]
    · simp [levy_nonpos b (show y-x ≤ 0 by linarith)]
  rw [← levy_conv ha hb h, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro x
  by_cases hx : x ≤ 0
  · rw [indicator_of_notMem (show x ∉ Ioo 0 y from fun hx' => hx.not_gt hx'.1)]
    simp [levy_nonpos _ hx]
  by_cases hy : x < y
  · rw [indicator_of_mem (show x ∈ Ioo 0 y from ⟨not_le.mp hx, hy⟩)]
  rw [indicator_of_notMem (show x ∉ Ioo 0 y from fun hx' => hy hx'.2)]
  simp [levy_nonpos b (show y-x ≤ 0 by linarith)]

lemma add_push {f g F : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hF : Measurable F) :
    ∫⁻ x, f x * ∫⁻ y, g y * F (x+y) =
    ∫⁻ t, (∫⁻ x, f x * g (t-x)) * F t := by
  calc
    _ = ∫⁻ x, ∫⁻ t, (f x * g (t-x)) * F t := by
      apply lintegral_congr
      intro x
      rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left_eq_self
        (μ:=volume) (fun t => (f x * g (t-x))*F t) x]
      simp only [add_sub_cancel_left, mul_assoc]
    _ = _ := by
      rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
      apply lintegral_congr
      intro t
      rw [lintegral_mul_const _ (by fun_prop)]

lemma levy_push {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, levy a x * ∫⁻ y, levy b y * F (x+y) =
    ENNReal.ofReal (√(2*π)) * ∫⁻ t, levy (a+b) t * F t := by
  rw [add_push (by unfold levy; fun_prop) (by unfold levy; fun_prop) hF,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [levy_conv_all ha hb, mul_assoc]

lemma levy_scale (a : ℝ) (F : ℝ → ℝ≥0∞) :
    ∫⁻ x, levy a x * F (x/4) = ∫⁻ x, levy (a/2) x * F x := by
  have hd (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (fun z => 4*z) 4 univ x := by
    simpa using ((hasDerivAt_id' x).const_mul 4).hasDerivWithinAt (s:=univ)
  have hi : InjOn (fun x : ℝ => 4*x) univ := by
    intro x _ y _ h
    exact mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) h
  have hs : (fun x : ℝ => 4*x) '' univ = univ := by
    exact eq_univ_of_forall fun z => ⟨z/4, mem_univ _, by ring⟩
  have e := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hi
    (fun x => levy a x * F (x/4))
  rw [hs, Measure.restrict_univ] at e
  refine e.trans (lintegral_congr fun x => ?_)
  rw [mul_div_cancel_left₀ x (by norm_num : (4:ℝ) ≠ 0), ← mul_assoc, abs_of_pos (by norm_num : (0:ℝ)<4)]
  congr 1
  unfold levy
  rw [← ENNReal.ofReal_mul (by norm_num), Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show √(4:ℝ) = 2 by norm_num, show -(a/2)^2/(2*x) = -a^2/(2*(4*x)) by ring]
  congr 1
  ring

lemma levy_avg {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, levy a x * ∫⁻ y, levy b y * F ((x+y)/4) =
    ENNReal.ofReal (√(2*π)) * ∫⁻ t, levy ((a+b)/2) t * F t := by
  have e (x : ℝ) := levy_scale b (fun y => F (x/4 + y))
  simp only [add_div]
  simp_rw [e]
  rw [levy_scale a (fun x => ∫⁻ y, levy (b/2) y * F (x+y)),
      levy_push (by positivity) (by positivity) hF, ← add_div]

lemma levy_tilt {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (x : ℝ) :
    levy 1 x * ENNReal.ofReal (Bounds.term a z (1/x)) =
    ENNReal.ofReal (z/a) * levy a x := by
  rcases le_or_gt x 0 with hx|hx
  · simp [levy_nonpos _ hx]
  unfold levy Bounds.term
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_mul_eq_mul_div, mul_mul_mul_comm, ← exp_add,
    show -(1:ℝ)^2/(2*x) + -((a^2-1)/2)*(1/x) = -a^2/(2*x) by ring]
  field_simp

lemma merge_term {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, levy 1 x * ENNReal.ofReal (Bounds.term a z (1/x)) *
      ∫⁻ y, levy 1 y * F ((x+y)/4)) =
    ENNReal.ofReal (√(2*π)) *
      ∫⁻ t, levy 1 t * ENNReal.ofReal (Bounds.adjTerm a z (1/t)) * F t := by
  unfold Bounds.adjTerm
  simp_rw [levy_tilt ha hz, levy_tilt (show 0 < (a+1)/2 by positivity)
    (show 0 ≤ z*(a+1)/(2*a) by positivity),
    show z*(a+1)/(2*a)/((a+1)/2) = z/a by field_simp]
  simp only [mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, levy_avg ha one_pos hF,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ac_rfl

lemma merge_sum {p q s t : ℝ → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hs : ∀ x, 0 ≤ s x) (ht : ∀ x, 0 ≤ t x)
    (mp : Measurable p) (mq : Measurable q)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    (e : (∫⁻ x, levy 1 x * ENNReal.ofReal (p (1/x)) *
      ∫⁻ y, levy 1 y * F ((x+y)/4)) =
    ENNReal.ofReal (√(2*π)) * ∫⁻ x, levy 1 x * ENNReal.ofReal (q (1/x)) * F x)
    (e' : (∫⁻ x, levy 1 x * ENNReal.ofReal (s (1/x)) *
      ∫⁻ y, levy 1 y * F ((x+y)/4)) =
    ENNReal.ofReal (√(2*π)) * ∫⁻ x, levy 1 x * ENNReal.ofReal (t (1/x)) * F x) :
    (∫⁻ x, levy 1 x * ENNReal.ofReal ((p+s) (1/x)) *
      ∫⁻ y, levy 1 y * F ((x+y)/4)) =
    ENNReal.ofReal (√(2*π)) * ∫⁻ x, levy 1 x * ENNReal.ofReal ((q+t) (1/x)) * F x := by
  simp only [Pi.add_apply, ENNReal.ofReal_add (hp _) (hs _), ENNReal.ofReal_add (hq _) (ht _),
    mul_add, add_mul]
  rw [lintegral_add_left (by unfold levy; fun_prop),
    lintegral_add_left (by unfold levy; fun_prop), e, e', mul_add]

theorem merge_P {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, levy 1 x * ENNReal.ofReal (Bounds.P (1/x)) *
      ∫⁻ y, levy 1 y * F ((x+y)/4)) =
    ENNReal.ofReal (√(2*π)) * ∫⁻ x, levy 1 x * ENNReal.ofReal (Bounds.Q (1/x)) * F x := by
  let p := Bounds.term
  let q := Bounds.adjTerm
  have h1 := merge_term (by norm_num : (0:ℝ)<1.133) (by norm_num : (0:ℝ)≤1000) hF
  have h2 := merge_term (by norm_num : (0:ℝ)<2.348) (by norm_num : (0:ℝ)≤1138) hF
  have h3 := merge_term (by norm_num : (0:ℝ)<4.976) (by norm_num : (0:ℝ)≤2184) hF
  have h4 := merge_term (by norm_num : (0:ℝ)<10.215) (by norm_num : (0:ℝ)≤4420) hF
  refine merge_sum ?_ ?_ ?_ ?_ ?_ ?_ hF
    (merge_sum ?_ ?_ ?_ ?_ ?_ ?_ hF (merge_sum ?_ ?_ ?_ ?_ ?_ ?_ hF h1 h2) h3) h4
  all_goals first
    | intro x; simp only [Pi.add_apply, Bounds.adjTerm, Bounds.term]; positivity
    | unfold Bounds.adjTerm Bounds.term <;> fun_prop
    | unfold Bounds.term <;> fun_prop

open Matrix
open scoped Matrix
namespace Cone
local instance mspace {i j : Type} : MeasurableSpace (Matrix i j ℝ) := borel _
local instance mbor {i j : Type} : BorelSpace (Matrix i j ℝ) := ⟨rfl⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def positive (A : Matrix ι ι ℝ) := ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v

lemma pd_iff (A : Matrix ι ι ℝ) : A.PosDef ↔ A.IsSymm ∧ positive A := by
  rw [posDef_iff_dotProduct_mulVec]
  simp [positive, IsHermitian, IsSymm]

lemma positive_open : IsOpen {A : Matrix ι ι ℝ | positive A} := by
  let S := Metric.sphere (0 : ι → ℝ) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let g := fun z : Matrix ι ι ℝ × S => (z.2.val ⬝ᵥ z.1 *ᵥ z.2.val)
  have hg : Continuous g := by
    simp only [g, mulVec, dotProduct]
    have h1 (i : ι) : Continuous (fun z : Matrix ι ι ℝ × S => z.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    exact continuous_finsetSum _ fun i _ => (h1 i).mul (continuous_finsetSum _ fun j _ =>
      Continuous.mul (by fun_prop) (h1 j))
  have he : {A : Matrix ι ι ℝ | positive A}ᶜ = Prod.fst '' {z | g z ≤ 0} := by
    ext A
    change (¬ positive A) ↔ _
    simp only [positive, not_forall, not_lt]
    constructor
    · rintro ⟨v,hv,h⟩
      have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      let u := ‖v‖⁻¹ • v
      have hu : u ∈ S := by
        simp [S, Metric.mem_sphere, u, norm_smul, hn]
      refine ⟨(A,⟨u,hu⟩),?_,rfl⟩
      change u ⬝ᵥ A *ᵥ u ≤ 0
      rw [show u = ‖v‖⁻¹ • v from rfl, mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
    · rintro ⟨⟨A,v⟩,h,rfl⟩
      refine ⟨v.val,?_,h⟩
      intro he
      have hm := v.property
      simp [S, Metric.mem_sphere, he] at hm
  rw [← isClosed_compl_iff, he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le hg continuous_const)

lemma pd_meas : MeasurableSet {A : Matrix ι ι ℝ | A.PosDef} := by
  simp_rw [pd_iff]
  exact (isClosed_eq (show Continuous (fun A : Matrix ι ι ℝ => Aᵀ) by fun_prop)
    continuous_id).measurableSet.inter positive_open.measurableSet

lemma inv_mono {A : Matrix ι ι ℝ} (ha : A.PosDef)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) {v : ι → ℝ} (h : 0 ≤ A *ᵥ v) : 0 ≤ v := by
  let p := fun i => max (v i) 0
  let n := fun i => max (-v i) 0
  have hp (i) : 0 ≤ p i := le_max_right .. 
  have hn (i) : 0 ≤ n i := le_max_right ..
  have he : v = p - n := by ext i; simp only [p,n,Pi.sub_apply]; grind
  have hcross : n ⬝ᵥ A *ᵥ p ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hij : i = j
    · subst j
      rcases le_total (v i) 0 with hi|hi
      · simp [p, max_eq_right hi]
      · simp [n, max_eq_right (neg_nonpos.mpr hi)]
    exact mul_nonpos_of_nonneg_of_nonpos (hn _)
      (mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) (hp _))
  have hn0 : n = 0 := by
    by_contra hne
    have hl : 0 ≤ n ⬝ᵥ A *ᵥ v :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hn i) (h i)
    rw [he, mulVec_sub, dotProduct_sub] at hl
    linarith [((pd_iff A).mp ha).2 n hne]
  rw [he, hn0, sub_zero]
  exact hp

lemma inv_entry {A : Matrix ι ι ℝ} (ha : A.PosDef)
    (hoff : ∀ i j, i ≠ j → A i j ≤ 0) (i j : ι) : 0 ≤ A⁻¹ i j := by
  have v : 0 ≤ A *ᵥ (A⁻¹.col j) := by
    intro k
    change 0 ≤ (A * A⁻¹) k j
    rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp ha.isUnit), one_apply]
    split <;> norm_num
  exact inv_mono ha hoff v i

def mass (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, A i j

lemma mass_nn {A : Matrix ι ι ℝ} (h : ∀ i j, 0 ≤ A i j) : 0 ≤ mass A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h i j

lemma entry_mass {A : Matrix ι ι ℝ} (h : ∀ i j, 0 ≤ A i j) (i j : ι) :
    A i j ≤ mass A :=
  (Finset.single_le_sum (f:=fun j => A i j) (fun j _ => h i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun i => ∑ j, A i j)
      (fun i _ => Finset.sum_nonneg (fun j _ => h i j)) (Finset.mem_univ i))

lemma row_mass {A : Matrix ι ι ℝ} (h : ∀ i j, 0 ≤ A i j) (i : ι) :
    ∑ j, A i j ≤ mass A :=
  Finset.single_le_sum (f:=fun i => ∑ j, A i j)
    (fun i _ => Finset.sum_nonneg (fun j _ => h i j)) (Finset.mem_univ i)

lemma det_bound (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix ι ι ℝ, (∀ i j, 0 ≤ A i j) →
      A.det ≤ C*(1+mass A)^Fintype.card ι := by
  let K := Set.Icc (0:ι → ι → ℝ) (fun _ _ => (1:ℝ))
  let f := fun v : ι → ι → ℝ => (Matrix.of v).det
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ι → ι → ℝ)) (b:=fun _ _ => (1:ℝ))).bddAbove_image hf.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le one_pos (le_max_left _ _), fun A ha => ?_⟩
  let r := 1+mass A
  have hr : 0 < r := add_pos_of_pos_of_nonneg one_pos (mass_nn ha)
  let B := fun i j => r⁻¹ * A i j
  have hb : B ∈ K := by
    constructor
    · exact fun i j => mul_nonneg (inv_nonneg.mpr hr.le) (ha i j)
    · intro i j
      exact (inv_mul_le_iff₀ hr).mpr (by dsimp [r]; linarith [entry_mass ha i j])
  have h : (r⁻¹ • A).det ≤ max 1 C :=
    (show f B ≤ C from hC ⟨B,hb,rfl⟩).trans (le_max_right _ _)
  rw [det_smul, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
  rw [mul_comm]
  exact h

lemma det_est (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Matrix ι ι ℝ, A.PosDef →
      (∀ i j, i ≠ j → A i j ≤ 0) →
      (√A.det)⁻¹ ≤ C * (1+mass A⁻¹)^Fintype.card ι := by
  obtain ⟨C,hC,h⟩ := det_bound ι
  refine ⟨1+C, by positivity, fun A ha hoff => ?_⟩
  have hn := inv_entry ha hoff
  have hm := mass_nn hn
  have hd := ha.det_pos
  have e : (√A.det)⁻¹ ^ 2 ≤ C * (1+mass A⁻¹)^Fintype.card ι := by
    rw [inv_pow, Real.sq_sqrt hd.le, ← Ring.inverse_eq_inv, ← det_nonsing_inv]
    exact h _ hn
  have hp := one_le_pow₀ (show 1 ≤ 1+mass A⁻¹ by linarith) (n:=Fintype.card ι)
  nlinarith [sq_nonneg ((√A.det)⁻¹-1)]

lemma poly_exp_bound (n : ℕ) (a : ℝ) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 0 ≤ x → (1+x)^n * exp (-a*x) ≤ C := by
  let t := a / ((n:ℝ)+1)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨(1+t⁻¹)^n, by positivity, fun x hx => ?_⟩
  have h : 1+x ≤ (1+t⁻¹)*exp (t*x) := by
    have e1 := Real.add_one_le_exp (t*x)
    have e2 := (le_inv_mul_iff₀ ht).mpr (show t*x ≤ exp (t*x) by linarith)
    linarith [show 0 ≤ t*x by positivity]
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h n)
    (Real.exp_pos (-a*x)).le
  rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add] at hl
  apply hl.trans
  apply mul_le_of_le_one_right (by positivity)
  rw [Real.exp_le_one_iff]
  have he : t*((n:ℝ)+1) = a := div_mul_cancel₀ _ (by positivity)
  nlinarith [congrArg (fun z : ℝ => z*x) he, show 0 ≤ t*x by positivity]

lemma meas_inv : Measurable (fun A : Matrix ι ι ℝ => A⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact (continuous_id.matrix_det.measurable.inv).smul
    continuous_id.matrix_adjugate.measurable

lemma lim_inv {X : Type} {l : Filter X} {f : X → Matrix ι ι ℝ} {A : Matrix ι ι ℝ}
    (h : Tendsto f l (𝓝 A)) (ha : A.det ≠ 0) :
    Tendsto (fun i => (f i)⁻¹) l (𝓝 A⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((continuous_id.matrix_det.tendsto A |>.comp h).inv₀ ha).smul
    (continuous_id.matrix_adjugate.tendsto A |>.comp h)

lemma ms_cont : Continuous (mass (ι:=ι)) := by
  unfold mass
  fun_prop

def env (v : ι → ℝ) := ∏ i, Set.indicator (Ioi (0:ℝ)) (fun x => exp (-(1/2)*x)) (v i)
lemma env_int : Integrable (env (ι:=ι)) := by
  have h : Integrable (Set.indicator (Ioi (0:ℝ)) (fun x => exp (-(1/2)*x))) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ)<0) 0).integrable_indicator measurableSet_Ioi
  exact Integrable.fintype_prod (μ:=fun _ => volume) (fun _ => h)

lemma env_nn (v : ι → ℝ) : 0 ≤ env v := by
  exact Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _

def amp (J G : Matrix ι ι ℝ) (o : ι) : ℝ := √(1+∑ j, J o j * (∑ k, G j k))

lemma amp_le {J G : Matrix ι ι ℝ} (o : ι)
    (hj : ∀ i j, 0 ≤ J i j) (hg : ∀ i j, 0 ≤ G i j) :
    amp J G o ≤ (1+mass J) * (1+mass G) := by
  have h1 : ∑ j, J o j * (∑ k, G j k) ≤ mass J * mass G := by
    calc
      _ ≤ ∑ j, J o j * mass G := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (row_mass hg j) (hj _ _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (row_mass hj _) (mass_nn hg)
  have h2 := mass_nn hj
  have h3 := mass_nn hg
  apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  nlinarith [one_le_pow₀ (show 1 ≤ (1+mass J)*(1+mass G) by nlinarith) (n:=2),
    sq_nonneg ((1+mass J)*(1+mass G)-1)]

open Classical in
def factor (J A : Matrix ι ι ℝ) (b : ℝ) (o : ι) : ℝ :=
  if A.PosDef then amp J A⁻¹ o * exp (-(b^2/2)*mass A⁻¹) * (√A.det)⁻¹ else 0

def ff (W J : Matrix ι ι ℝ) (b : ℝ) (o : ι) (v : ι → ℝ) :=
  env v * factor J (Matrix.diagonal v-W) b o

lemma ff_meas (W J : Matrix ι ι ℝ) (b : ℝ) (o : ι) : Measurable (ff W J b o) := by
  have hd : Measurable (fun v => (Matrix.diagonal v-W)) :=
    (show Continuous (fun v => (Matrix.diagonal v-W)) by fun_prop).measurable
  have hi := meas_inv.comp hd
  have hp := hd pd_meas
  unfold ff env factor
  refine Measurable.mul ?_ (Measurable.ite hp ?_ measurable_const)
  · fun_prop (disch := exact measurableSet_Ioi)
  · have ht : Continuous (fun B : Matrix ι ι ℝ => amp J B o) := by unfold amp; fun_prop
    exact ((ht.measurable.comp hi).mul ((measurable_const.mul (ms_cont.measurable.comp hi)).exp)).mul
      ((continuous_id.matrix_det.measurable.comp hd).sqrt.inv)

lemma ff_nn (W J : Matrix ι ι ℝ) (b : ℝ) (o : ι) (v : ι → ℝ) :
    0 ≤ ff W J b o v := by
  apply mul_nonneg (env_nn v)
  unfold factor amp
  split <;> positivity

set_option maxHeartbeats 1400000 in
lemma factor_est (ι : Type) [Fintype ι] [DecidableEq ι] (l L : ℝ) (hl : 0 < l) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A J : Matrix ι ι ℝ) (b : ℝ) (o : ι),
    (∀ i j, i ≠ j → A i j ≤ 0) → (∀ i j, 0 ≤ J i j) → mass J ≤ L → l ≤ b →
      ‖factor J A b o‖ ≤ C ∧ ‖factor J A b o‖ ≤ C * √A.det := by
  obtain ⟨C,hC,hd⟩ := det_est ι
  obtain ⟨D,hD,hp⟩ := poly_exp_bound (2*Fintype.card ι+1) (l^2/2) (by positivity)
  refine ⟨(1+L)*(1+C)^2*D, by positivity, fun A J b o hoff hj hj' hb => ?_⟩
  unfold factor
  split
  next ha =>
    let s := mass A⁻¹
    let k := Fintype.card ι
    let r := (√A.det)⁻¹
    let t := (1+C)*(1+s)^k
    have hn := inv_entry ha hoff
    have hs : 0 ≤ s := mass_nn hn
    have h1 : 1 ≤ t := one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_pow₀ (by linarith : 1 ≤ 1+s))
    have h2 : r ≤ t := (hd A ha hoff).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
    have h3 := (amp_le o hj hn).trans (mul_le_mul_of_nonneg_right (add_le_add_right hj' 1)
      (show 0 ≤ 1+s by positivity))
    have h4 : exp (-(b^2/2)*s) ≤ exp (-(l^2/2)*s) := by
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (by nlinarith) hs
    have h5 : 0 ≤ amp J A⁻¹ o := sqrt_nonneg _
    have h6 : amp J A⁻¹ o * exp (-(b^2/2)*s) * t^2 ≤ (1+L)*(1+C)^2*D := by
      apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 (exp_pos _).le
        (by positivity)) (sq_nonneg t))
      apply le_trans _ (mul_le_mul_of_nonneg_left (hp s hs) (by positivity : 0 ≤ (1+L)*(1+C)^2))
      unfold t k
      rw [pow_succ _ (2*Fintype.card ι), pow_mul']
      apply le_of_eq
      ring
    rw [Real.norm_of_nonneg (by positivity)]
    have hroot := Real.sqrt_pos.mpr ha.det_pos
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_left
        (h2.trans (by nlinarith : t ≤ t^2)) (by positivity)) h6
    · rw [← div_le_iff₀ hroot, div_eq_mul_inv, mul_assoc, ← sq]
      exact le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold r; positivity : 0 ≤ r) h2 2) (by positivity)) h6
  next =>
    rw [norm_zero]
    constructor <;> positivity

variable {X : Type} {l : Filter X}

lemma factor_lim {A J : Matrix ι ι ℝ} {b : ℝ} {As Js : X → Matrix ι ι ℝ} {bs : X → ℝ}
    (ha : Tendsto As l (𝓝 A)) (hj : Tendsto Js l (𝓝 J)) (hb : Tendsto bs l (𝓝 b))
    (hs : A.IsSymm) (hsy : ∀ᶠ x in l, (As x).IsSymm) (o : ι)
    {C : ℝ} (hc : ∀ᶠ x in l, ‖factor (Js x) (As x) (bs x) o‖ ≤ C * √(As x).det) :
    Tendsto (fun x => factor (Js x) (As x) (bs x) o) l (𝓝 (factor J A b o)) := by
  classical
  have hd : Tendsto (fun x => (As x).det) l (𝓝 A.det) := (continuous_id.matrix_det.tendsto A).comp ha
  by_cases h : A.PosDef
  · have he := ha.eventually (positive_open.mem_nhds ((pd_iff A).mp h).2)
    have hi := lim_inv ha h.det_pos.ne'
    have hm := (ms_cont.tendsto A⁻¹).comp hi
    have hcont : Continuous (fun p : Matrix ι ι ℝ × Matrix ι ι ℝ => amp p.1 p.2 o) := by
      unfold amp; fun_prop
    have hu := (hcont.tendsto (J,A⁻¹)).comp (hj.prodMk_nhds hi)
    unfold factor
    rw [if_pos h]
    apply Tendsto.congr' _ ((hu.mul ((((hb.pow 2).div_const 2).neg.mul hm).rexp)).mul
      (hd.sqrt.inv₀ (Real.sqrt_pos.mpr h.det_pos).ne'))
    filter_upwards [he, hsy] with x hx hx'
    rw [if_pos ((pd_iff _).mpr ⟨hx',hx⟩)]
    rfl
  rw [show factor J A b o = 0 by simp [factor,h]]
  by_cases hh : A.det = 0
  · refine squeeze_zero_norm' hc ?_
    simpa only [hh, Real.sqrt_zero, mul_zero] using hd.sqrt.const_mul C
  have hn : ¬ A.PosSemidef := fun hp => h (hp.posDef_iff_det_ne_zero.mpr hh)
  rw [posSemidef_iff_dotProduct_mulVec] at hn
  have hherm : A.IsHermitian := by simpa [IsHermitian, IsSymm] using hs
  obtain ⟨v,hv⟩ := not_forall.mp (fun g => hn ⟨hherm,g⟩)
  have hv' : Continuous (fun B : Matrix ι ι ℝ => star v ⬝ᵥ B *ᵥ v) := by
    simp only [dotProduct,mulVec]; fun_prop
  apply tendsto_const_nhds.congr'
  filter_upwards [((hv'.tendsto A).comp ha).eventually (gt_mem_nhds (lt_of_not_ge hv))] with x hx
  have hn' : ¬(As x).PosDef := fun hp => (not_lt_of_ge (hp.posSemidef.dotProduct_mulVec_nonneg v)) hx
  simp [factor, hn']

lemma off {W : Matrix ι ι ℝ} (hw : ∀ i j, 0 ≤ W i j) (v : ι → ℝ) :
    ∀ i j, i ≠ j → (Matrix.diagonal v-W) i j ≤ 0 := by
  intro i j hij
  simp [diagonal_apply, hij, hw]

lemma ff_int {W J : Matrix ι ι ℝ} {b : ℝ} (o : ι)
    (hw : ∀ i j, 0 ≤ W i j) (hj : ∀ i j, 0 ≤ J i j) (hb : 0 < b) :
    Integrable (ff W J b o) := by
  obtain ⟨C,hC,h⟩ := factor_est ι b (mass J) hb (mass_nn hj)
  apply (env_int.mul_const C).mono' (ff_meas W J b o).aestronglyMeasurable
  filter_upwards with v
  rw [ff, norm_mul, Real.norm_of_nonneg (env_nn v)]
  exact mul_le_mul_of_nonneg_left (h _ _ _ _ (off hw v) hj le_rfl le_rfl).1 (env_nn v)

lemma ff_lim [l.IsCountablyGenerated] {W J : Matrix ι ι ℝ} {b : ℝ}
    {Ws Js : X → Matrix ι ι ℝ} {bs : X → ℝ} (o : ι)
    (hw : Tendsto Ws l (𝓝 W)) (hj : Tendsto Js l (𝓝 J)) (hb : Tendsto bs l (𝓝 b))
    (hs : W.IsSymm) (hbp : 0 < b)
    (hn : ∀ᶠ x in l, (Ws x).IsSymm ∧ (∀ i j, 0 ≤ Ws x i j) ∧ (∀ i j, 0 ≤ Js x i j)) :
    Tendsto (fun x => ∫ v, ff (Ws x) (Js x) (bs x) o v) l (𝓝 (∫ v, ff W J b o v)) := by
  let L := |mass J| + 1
  obtain ⟨C,hC,h⟩ := factor_est ι (b/2) L (by positivity) (by unfold L; positivity)
  have he : ∀ᶠ x in l, ∀ v : ι → ℝ,
      ‖factor (Js x) (Matrix.diagonal v - Ws x) (bs x) o‖ ≤ C ∧
      ‖factor (Js x) (Matrix.diagonal v - Ws x) (bs x) o‖ ≤ C * √(Matrix.diagonal v - Ws x).det := by
    filter_upwards [hn, hb.eventually (lt_mem_nhds (half_lt_self hbp)),
      ((ms_cont.tendsto J).comp hj).eventually
        (gt_mem_nhds (show mass J < L by unfold L; linarith [le_abs_self (mass J)]))] with x hx hx1 hx2
    intro v
    exact h _ _ _ _ (off hx.2.1 v) hx.2.2 (le_of_lt hx2) hx1.le
  refine tendsto_integral_filter_of_dominated_convergence (fun v => env v * C)
    (Eventually.of_forall fun x => (ff_meas ..).aestronglyMeasurable) ?_
    (env_int.mul_const C) ?_
  · filter_upwards [he] with x hx
    filter_upwards with v
    rw [ff, norm_mul, Real.norm_of_nonneg (env_nn v)]
    exact mul_le_mul_of_nonneg_left (hx v).1 (env_nn v)
  · filter_upwards with v
    apply Tendsto.const_mul
    apply factor_lim (hw.const_sub _) hj hb
    · exact (Matrix.isSymm_diagonal _).sub hs
    · filter_upwards [hn] with x hx
      exact (Matrix.isSymm_diagonal _).sub hx.1
    · filter_upwards [he] with x hx
      exact (hx v).2

lemma mass_sub_diag (W : Matrix ι ι ℝ) (v : ι → ℝ) :
    mass (Matrix.diagonal v - W) = (∑ i, v i) - mass W := by
  simp [mass, Matrix.diagonal_apply, Finset.sum_sub_distrib]

lemma env_eq {W : Matrix ι ι ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (v : ι → ℝ) (hp : (Matrix.diagonal v - W).PosDef) :
    env v = exp (-(∑ i, v i)/2) := by
  have h (i : ι) : 0 < v i := by
    have e := hp.diag_pos (i:=i)
    rw [Matrix.sub_apply, diagonal_apply_eq] at e
    linarith [hw i i]
  unfold env
  have hx (i) : v i ∈ Ioi 0 := h i
  simp only [Set.indicator_of_mem (hx _)]
  rw [← Real.exp_sum, ← Finset.mul_sum]
  congr 1
  ring

lemma bquad (G : Matrix ι ι ℝ) (b : ℝ) :
    (∑ i, b * (G *ᵥ (fun _ => b)) i) = b^2 * mass G := by
  simp only [mass, mulVec, dotProduct, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

def volumeZ (W J : Matrix ι ι ℝ) (b : ℝ) (o : ι) :=
  exp (mass W/2) * ∫ v, ff W J b o v

lemma volumeZ_lim [l.IsCountablyGenerated] {W J : Matrix ι ι ℝ} {b : ℝ}
    {Ws Js : X → Matrix ι ι ℝ} {bs : X → ℝ} (o : ι)
    (hw : Tendsto Ws l (𝓝 W)) (hj : Tendsto Js l (𝓝 J)) (hb : Tendsto bs l (𝓝 b))
    (hs : W.IsSymm) (hbp : 0 < b)
    (hn : ∀ᶠ x in l, (Ws x).IsSymm ∧ (∀ i j, 0 ≤ Ws x i j) ∧ (∀ i j, 0 ≤ Js x i j)) :
    Tendsto (fun x => volumeZ (Ws x) (Js x) (bs x) o) l (𝓝 (volumeZ W J b o)) :=
  (((ms_cont.tendsto W |>.comp hw).div_const 2).rexp).mul (ff_lim o hw hj hb hs hbp hn)

lemma Z_eq {n : ℕ} (J : RealMatrix n) (o : Fin n) (b : ℝ)
    {W : RealMatrix n} (hw : ∀ i j, 0 ≤ W i j) :
    (∫ v in {v | (Matrix.diagonal v-W).PosDef},
      amp J (Matrix.diagonal v-W)⁻¹ o *
        betaWeight (Matrix.diagonal v-W) (fun _ => b)) =
    exp (n*b) * volumeZ W J b o := by
  have hm : MeasurableSet {v | (Matrix.diagonal v-W).PosDef} :=
    (show Continuous (fun v : Sites n => (Matrix.diagonal v-W)) by fun_prop).measurable pd_meas
  unfold volumeZ
  rw [← integral_indicator hm, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : (Matrix.diagonal v-W).PosDef
  · rw [indicator_of_mem (show v ∈ {v | (Matrix.diagonal v-W).PosDef} from hv),
      ff, factor, if_pos hv, env_eq hw _ hv]
    unfold betaWeight
    rw [show (∑ i, ∑ j, (Matrix.diagonal v - W) i j) = _ from mass_sub_diag W v, bquad]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show -((∑ i, v i) - mass W) / 2 - b ^ 2 * mass (Matrix.diagonal v - W)⁻¹ / 2 + n*b =
          n*b + mass W/2 + (-(∑ i, v i)/2) + (-(b^2/2)*mass (Matrix.diagonal v-W)⁻¹) by ring,
      Real.exp_add, Real.exp_add, Real.exp_add]
    ring
  · simp [indicator_of_notMem (show v ∉ {v | (Matrix.diagonal v-W).PosDef} from hv), ff, factor, hv]

lemma rescale {n : ℕ} (W : RealMatrix n) (o : Fin n)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (hw : ∀ i j, 0 ≤ W i j) :
    sigmaMoment W (fun _ => q) r (1/2) o =
      √q * volumeZ (r • W) (r • W) (r*q) o / volumeZ (r • W) 0 (r*q) o := by
  let U := r • W
  have hu (i j) : 0 ≤ U i j := mul_nonneg hr.le (hw i j)
  have h (G : RealMatrix n) :
      (q+(W *ᵥ (G *ᵥ fun _ => r*q)) o)^(1/2:ℝ) = √q * amp U G o := by
    rw [← Real.sqrt_eq_rpow, amp, ← Real.sqrt_mul hq.le]
    congr 1
    simp only [U, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul,
      mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hden := Z_eq 0 o (r*q) hu
  simp only [amp, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Real.sqrt_one, one_mul] at hden
  unfold sigmaMoment betaMatrix
  dsimp only
  simp_rw [h, mul_assoc]
  rw [integral_const_mul, Z_eq U o (r*q) hu, hden]
  change √q * (exp (n*(r*q)) * volumeZ U U (r*q) o) / (exp (n*(r*q)) * volumeZ U 0 (r*q) o) =
    √q * volumeZ U U (r*q) o / volumeZ U 0 (r*q) o
  rw [mul_left_comm, mul_div_mul_left _ _ (Real.exp_pos _).ne']


def block (a : ℝ) : Matrix ι ι ℝ := Matrix.of (fun _ _ => a)

lemma block_symm (a : ℝ) : (block (ι:=ι) a).IsSymm := by
  ext i j; rfl

lemma block_vec (a : ℝ) (x : ι → ℝ) :
    block a *ᵥ x = (a*(∑ i, x i)) • (1 : ι → ℝ) := by
  ext i
  simp [mulVec,dotProduct,block,Finset.mul_sum]

lemma block_quad (a : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (block a *ᵥ x) = a*(∑ i, x i)^2 := by
  rw [block_vec, dotProduct_smul, smul_eq_mul]
  simp [dotProduct, pow_two, mul_assoc]

lemma block_det {A : Matrix ι ι ℝ} (h : A.PosDef) (a : ℝ) :
    (A - block a).det = A.det * (1 - a * mass A⁻¹) := by
  have e : A - block a = A + replicateCol Unit (fun _ => (1:ℝ)) * replicateRow Unit (fun _ => -a) := by
    ext i j
    simp [Matrix.mul_apply, block, sub_eq_add_neg]
  rw [e, det_add_replicateCol_mul_replicateRow ((isUnit_iff_isUnit_det A).mp h.isUnit)]
  congr 1
  rw [det_unique]
  simp [Matrix.mul_apply,mass,Finset.mul_sum, sub_eq_add_neg]
  rw [Finset.sum_comm]

lemma mass_eq (A : Matrix ι ι ℝ) : mass A = ∑ i, (A *ᵥ (1:ι → ℝ)) i := by
  simp [mass, mulVec, dotProduct]

lemma inv_ones {A : Matrix ι ι ℝ} (h : A.PosDef) :
    A *ᵥ (A⁻¹ *ᵥ (1:ι → ℝ)) = 1 := by
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp h.isUnit), one_mulVec]

lemma block_pd {A : Matrix ι ι ℝ} {a : ℝ} (ha : 0 ≤ a) :
    (A - block a).PosDef ↔ A.PosDef ∧ 0 < 1 - a * mass A⁻¹ := by
  constructor
  · intro h
    have hA : A.PosDef := by
      rw [pd_iff] at h ⊢
      constructor
      · simpa using h.1.add (block_symm a)
      intro x hx
      have hq := h.2 x hx
      rw [sub_mulVec, dotProduct_sub, block_quad] at hq
      linarith [mul_nonneg ha (sq_nonneg (∑ i, x i))]
    exact ⟨hA, pos_of_mul_pos_right ((block_det hA a) ▸ h.det_pos) hA.det_pos.le⟩
  rintro ⟨h,hm⟩
  rcases ha.eq_or_lt with he|ha
  · subst a
    rwa [show (block 0 : Matrix ι ι ℝ) = 0 by ext; rfl, sub_zero]
  have hs := ((pd_iff A).mp h).1
  refine (pd_iff _).mpr ⟨hs.sub (block_symm _),fun x hx => ?_⟩
  rw [sub_mulVec, dotProduct_sub, block_quad]
  let z := ∑ i, x i
  by_cases hz : z = 0
  · rw [show (∑ i, x i) = 0 from hz, zero_pow (by decide), mul_zero, sub_zero]
    exact ((pd_iff A).mp h).2 _ hx
  let w := A⁻¹ *ᵥ (1:ι → ℝ)
  have h1 : A *ᵥ w = 1 := inv_ones h
  have h2 : x ⬝ᵥ (1 : ι → ℝ) = z := by simp [dotProduct,z]
  have h3 : w ⬝ᵥ (1 : ι → ℝ) = mass A⁻¹ := by rw [mass_eq]; simp [w,dotProduct, mulVec]
  have h4 : w ⬝ᵥ (A *ᵥ x) = z := by
    have e := Matrix.dotProduct_transpose_mulVec A w x
    rw [hs.eq, h1,h2] at e
    exact e
  have hu := h.posSemidef.dotProduct_mulVec_nonneg (x - (a*z) • w)
  rw [star_trivial, mulVec_sub, mulVec_smul, h1, sub_dotProduct, smul_dotProduct,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul, h2,h3,h4,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at hu
  change 0 < x ⬝ᵥ A *ᵥ x - a*z^2
  linarith only [hu,mul_pos (show 0 < a*z^2 by positivity) hm]

lemma block_inv {A : Matrix ι ι ℝ} {a : ℝ} (ha : 0 ≤ a) (h : A.PosDef)
    (hm : 0 < 1 - a * mass A⁻¹) :
    (A-block a)⁻¹ *ᵥ (1:ι → ℝ) = (1 - a * mass A⁻¹)⁻¹ • (A⁻¹ *ᵥ (1:ι → ℝ)) := by
  have h' := (block_pd ha).mpr ⟨h,hm⟩
  have e : (A-block a) *ᵥ (A⁻¹ *ᵥ (1:ι → ℝ)) =
      (1-a*mass A⁻¹) • (1:ι → ℝ) := by
    rw [sub_mulVec, inv_ones h, block_vec, ← mass_eq, sub_smul, one_smul]
  have hu := congrArg (fun x => (A-block a)⁻¹ *ᵥ x) e
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h'.isUnit), one_mulVec,
    mulVec_smul] at hu
  rw [hu, inv_smul_smul₀ hm.ne']

lemma block_inv_mass {A : Matrix ι ι ℝ} {a : ℝ} (ha : 0 ≤ a) (h : A.PosDef)
    (hm : 0 < 1 - a * mass A⁻¹) :
    mass (A-block a)⁻¹ = (1 - a*mass A⁻¹)⁻¹ * mass A⁻¹ := by
  rw [mass_eq,block_inv ha h hm]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mass_eq]

def shift (c y : ℝ) := y/(1+c*y)
def unshift (c s : ℝ) := s/(1-c*s)
def boost (c s : ℝ) := exp (c/2)/√(1-c*s)
def domain (c : ℝ) := {s | 0 < s ∧ 0 < 1-c*s}

lemma shift_eq {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) :
    1-c*shift c y = 1/(1+c*y) := by
  unfold shift
  field_simp
  ring

lemma shift_pos {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) :
    shift c y ∈ domain c := by
  exact ⟨by unfold shift; positivity, by rw [shift_eq hc hy]; positivity⟩

lemma unshift_shift {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) :
    unshift c (shift c y) = y := by
  rw [unshift, shift_eq hc hy, shift]
  field_simp

lemma shift_image {c : ℝ} (hc : 0 ≤ c) : shift c '' Ioi 0 = domain c := by
  ext s
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact shift_pos hc hy
  · rintro ⟨hs,hs'⟩
    have he : 0 < unshift c s := div_pos hs hs'
    refine ⟨unshift c s, he, ?_⟩
    rw [shift, div_eq_iff (by positivity)]
    have ht : unshift c s * (1-c*s) = s := div_mul_cancel₀ _ hs'.ne'
    linear_combination ht

lemma shift_levy {c y : ℝ} (hc : 0 ≤ c) (hy : 0 < y) :
    ENNReal.ofReal |1/(1+c*y)^2| * (levy 1 (shift c y) * ENNReal.ofReal (boost c (shift c y))) =
      levy 1 y := by
  have hp := (shift_pos hc hy).1
  have ht := (shift_pos hc hy).2
  unfold levy boost
  rw [abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), shift_eq hc hy, shift, div_mul_div_comm,
    one_mul, one_mul, ← Real.exp_add, show -(1:ℝ)^2/(2*(y/(1+c*y))) + c/2 =
      -1^2/(2*y) by field_simp; ring, Real.sqrt_div hy.le, Real.sqrt_div (by norm_num : (0:ℝ)≤1), Real.sqrt_one]
  congr 1
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+c*y)]

lemma shift_formula {c : ℝ} (hc : 0 ≤ c) (F : ℝ → ℝ≥0∞) :
    (∫⁻ s in domain c, levy 1 s * ENNReal.ofReal (boost c s) * F s) =
      ∫⁻ y in Ioi 0, levy 1 y * F (shift c y) := by
  have hd (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (shift c) (1/(1+c*x)^2) (Ioi 0) x := by
    change 0 < x at hx
    have h := (hasDerivAt_id' x).fun_div (((hasDerivAt_id' x).const_mul c).const_add 1)
        (show 1+c*x ≠ 0 by positivity)
    convert h.hasDerivWithinAt (s:=Ioi (0:ℝ)) using 1 <;> try rfl
    ring
  have hi : InjOn (shift c) (Ioi 0) := by
    intro x hx y hy e
    rw [← unshift_shift hc (show 0 < x from hx), e, unshift_shift hc hy]
  have e := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi
    (fun s => levy 1 s * ENNReal.ofReal (boost c s) * F s)
  rw [shift_image hc] at e
  refine e.trans (setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_)
  rw [← mul_assoc, shift_levy hc hy]

def pair (A B : Matrix ι ι ℝ) := Matrix.fromBlocks A 0 0 B

lemma pair_mass (A B : Matrix ι ι ℝ) : mass (pair A B) = mass A + mass B := by
  simp [pair,mass,Fintype.sum_sum_type]

lemma pair_vec (A B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    pair A B *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x) (B *ᵥ y) := by
  simp [pair,fromBlocks_mulVec,Function.comp_def]

lemma pair_dot (x y u v : ι → ℝ) : Sum.elim x y ⬝ᵥ Sum.elim u v = x ⬝ᵥ u + y ⬝ᵥ v := by
  simp [dotProduct,Fintype.sum_sum_type]

lemma pair_pd (A B : Matrix ι ι ℝ) : (pair A B).PosDef ↔ A.PosDef ∧ B.PosDef := by
  constructor
  · intro h
    exact ⟨h.submatrix (e:=Sum.inl) Sum.inl_injective, h.submatrix (e:=Sum.inr) Sum.inr_injective⟩
  rintro ⟨ha,hb⟩
  apply (pd_iff _).mpr
  constructor
  · unfold IsSymm pair
    rw [fromBlocks_transpose, ((pd_iff _).mp ha).1.eq, ((pd_iff _).mp hb).1.eq, transpose_zero]
  intro x hx
  let l := x ∘ Sum.inl
  let r := x ∘ Sum.inr
  have e : x = Sum.elim l r := by ext i; cases i <;> rfl
  rw [e, pair_vec, pair_dot]
  by_cases hl : l = 0
  · have hr : r ≠ 0 := by
      intro hr
      apply hx
      rw [e,hl,hr]
      ext i; cases i <;> rfl
    simpa [hl] using ((pd_iff B).mp hb).2 r hr
  have h := hb.posSemidef.dotProduct_mulVec_nonneg r
  rw [star_trivial] at h
  exact add_pos_of_pos_of_nonneg (((pd_iff A).mp ha).2 l hl) h

lemma pair_inv {A B : Matrix ι ι ℝ} (ha : A.PosDef) (hb : B.PosDef) :
    (pair A B)⁻¹ = pair A⁻¹ B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [pair, pair, fromBlocks_multiply, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp ha.isUnit),
    mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hb.isUnit)]
  simp

def bmat (W : Matrix ι ι ℝ) (v : ι → ℝ) := Matrix.diagonal v - W

lemma pair_bmat (W : Matrix ι ι ℝ) (x y : ι → ℝ) :
    bmat (pair W W) (Sum.elim x y) = pair (bmat W x) (bmat W y) := by
  ext i j
  cases i <;> cases j <;> simp [pair,bmat,diagonal_apply]

open Classical in
def dens (A : Matrix ι ι ℝ) : ℝ≥0∞ :=
  if A.PosDef then ENNReal.ofReal (exp (-mass A/2)/√A.det) else 0

lemma meas_dens : Measurable (dens (ι:=ι)) := by
  unfold dens
  exact Measurable.ite pd_meas
    (((ms_cont.measurable.neg.div_const 2).exp.div
      continuous_id.matrix_det.measurable.sqrt).ennreal_ofReal) measurable_const

lemma pair_dens (A B : Matrix ι ι ℝ) : dens (pair A B) = dens A * dens B := by
  classical
  by_cases ha : A.PosDef
  swap
  · simp [dens,pair_pd,ha]
  by_cases hb : B.PosDef
  swap
  · simp [dens,pair_pd,hb]
  rw [dens, if_pos ((pair_pd A B).mpr ⟨ha,hb⟩), dens, if_pos ha, dens, if_pos hb,
    pair_mass, pair, det_fromBlocks_zero₂₁, Real.sqrt_mul ha.det_pos.le, neg_add,
    add_div, Real.exp_add]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def size (ι : Type) [Fintype ι] := (Fintype.card ι : ℝ)
def obs (A : Matrix ι ι ℝ) : ℝ := mass A⁻¹ / (size ι)^2
def hit (d : ι → ℝ) (A : Matrix ι ι ℝ) : ℝ := d ⬝ᵥ A⁻¹ *ᵥ 1

lemma size_pair : size (ι ⊕ ι) = 2 * size ι := by
  simp [size,two_mul]

lemma obs_pos [Nonempty ι] {A : Matrix ι ι ℝ} (ha : A.PosDef) : 0 < obs A := by
  have hm := ((pd_iff _).mp ha.inv).2 1 one_ne_zero
  rw [obs, mass_eq]
  have hs : 0 < size ι := by unfold size; positivity
  apply div_pos _ (sq_pos_of_pos hs)
  simpa [dotProduct] using hm

lemma obs_pair {A B : Matrix ι ι ℝ} (ha : A.PosDef) (hb : B.PosDef) :
    obs (pair A B) = (obs A+obs B)/4 := by
  rw [obs, pair_inv ha hb, pair_mass, size_pair, obs, obs]
  ring

lemma hit_pair {A B : Matrix ι ι ℝ} (ha : A.PosDef) (hb : B.PosDef) (d : ι → ℝ) :
    hit (Sum.elim d 0) (pair A B) = hit d A := by
  have he : (1 : ι ⊕ ι → ℝ) = Sum.elim (1 : ι → ℝ) (1 : ι → ℝ) := by ext i; cases i <;> rfl
  rw [hit, he, pair_inv ha hb, pair_vec, pair_dot, zero_dotProduct, add_zero]
  rfl

lemma obs_meas : Measurable (obs (ι:=ι)) :=
  (ms_cont.measurable.comp meas_inv).div_const _

lemma hit_meas (d : ι → ℝ) : Measurable (hit d) := by
  have h : Continuous (fun A : Matrix ι ι ℝ => d ⬝ᵥ A *ᵥ (1:ι → ℝ)) := by
    simp only [dotProduct,mulVec]; fun_prop
  exact h.measurable.comp meas_inv

lemma bmat_cont (W : Matrix ι ι ℝ) : Continuous (bmat W) := by unfold bmat; fun_prop

lemma pair_split (f : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ → ℝ≥0∞)
    (hf : Measurable f) (W : Matrix ι ι ℝ) :
    ∫⁻ v, dens (bmat (pair W W) v) * f (bmat (pair W W) v) =
    ∫⁻ x, dens (bmat W x) * ∫⁻ y, dens (bmat W y) * f (pair (bmat W x) (bmat W y)) := by
  have h := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : ι ⊕ ι => ℝ)
  rw [h.lintegral_map_equiv, Measure.volume_eq_prod]
  have h1 := (bmat_cont (pair W W)).measurable.comp h.measurable
  refine (lintegral_prod (μ:=(volume : Measure (ι → ℝ))) (ν:=(volume : Measure (ι → ℝ)))
    (fun z => dens (bmat (pair W W) ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm z)) *
      f (bmat (pair W W) ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm z)))
    ((meas_dens.comp h1).mul (hf.comp h1)).aemeasurable).trans ?_
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul' _ _ (by unfold dens; split <;> simp)]
  refine lintegral_congr fun y => ?_
  change dens (bmat (pair W W) (Sum.elim x y)) *
    f (bmat (pair W W) (Sum.elim x y)) = _
  rw [pair_bmat,pair_dens,mul_assoc]

lemma dens_simp {A : Matrix ι ι ℝ} (h : ¬ A.PosDef) : dens A = 0 := by simp [dens,h]

lemma combine_aux (d : ι → ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) (W : Matrix ι ι ℝ) :
    ∫⁻ v, dens (bmat (pair W W) v) *
      (ENNReal.ofReal (√(hit (Sum.elim d 0) (bmat (pair W W) v))) * f (obs (bmat (pair W W) v))) =
    ∫⁻ x, dens (bmat W x) * ENNReal.ofReal (√(hit d (bmat W x))) *
      ∫⁻ y, dens (bmat W y) * f ((obs (bmat W x)+obs (bmat W y))/4) := by
  rw [pair_split (fun A => ENNReal.ofReal (√(hit (Sum.elim d 0) A)) * f (obs A))
    (((hit_meas _).sqrt.ennreal_ofReal).mul (hf.comp obs_meas))]
  refine lintegral_congr fun x => ?_
  by_cases hx : (bmat W x).PosDef
  swap
  · simp [dens_simp hx]
  rw [mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun y => ?_
  by_cases hy : (bmat W y).PosDef
  swap
  · simp [dens_simp hy]
  rw [hit_pair hx hy, obs_pair hx hy]
  ac_rfl

def unitG := ENNReal.ofReal (√(2*π))

def Law (W : Matrix ι ι ℝ) (k : ℝ≥0∞) :=
  ∀ f : ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ v, dens (bmat W v) * f (obs (bmat W v)) = k * ∫⁻ y, levy 1 y * f y

def Major (W : Matrix ι ι ℝ) (d : ι → ℝ) (k : ℝ≥0∞) (p : ℝ → ℝ) :=
  ∀ f : ℝ → ℝ≥0∞, Measurable f →
    k * (∫⁻ y, levy 1 y * ENNReal.ofReal (p (1/y)) * f y) ≤
      ∫⁻ v, dens (bmat W v) *
        (ENNReal.ofReal (√(hit d (bmat W v))) * f (obs (bmat W v)))

lemma law_aux (f : ℝ → ℝ≥0∞) (hf : Measurable f) (W : Matrix ι ι ℝ) :
    ∫⁻ v, dens (bmat (pair W W) v) * f (obs (bmat (pair W W) v)) =
    ∫⁻ x, dens (bmat W x) *
      ∫⁻ y, dens (bmat W y) * f ((obs (bmat W x)+obs (bmat W y))/4) := by
  rw [pair_split (fun A => f (obs A)) (hf.comp obs_meas)]
  refine lintegral_congr fun x => ?_
  by_cases hx : (bmat W x).PosDef
  swap
  · simp [dens_simp hx]
  congr 1
  refine lintegral_congr fun y => ?_
  by_cases hy : (bmat W y).PosDef
  swap
  · simp [dens_simp hy]
  rw [obs_pair hx hy]

lemma Law.pair {k : ℝ≥0∞} {W : Matrix ι ι ℝ} (h : Law W k) :
    Law (pair W W) (k*k*unitG) := by
  intro f hf
  rw [law_aux f hf W]
  have e (x : ι → ℝ) := h (fun z => f ((obs (bmat W x)+z)/4)) (by fun_prop)
  simp_rw [e]
  let g := fun u => ∫⁻ y, levy 1 y * f ((u+y)/4)
  have hg : Measurable g := by unfold g levy; fun_prop
  rw [h (fun u => k*g u) (by fun_prop)]
  simp only [mul_left_comm (levy 1 _) k]
  rw [lintegral_const_mul _ (by unfold levy; fun_prop)]
  unfold g
  rw [levy_avg one_pos one_pos hf, show ((1:ℝ)+1)/2 = 1 by norm_num]
  unfold unitG
  ac_rfl

lemma Major.pair {k l : ℝ≥0∞} {W : Matrix ι ι ℝ} (h : Law W k)
    {d : ι → ℝ} (hh : Major W d l Bounds.P) :
    Major (pair W W) (Sum.elim d 0) (k*l*unitG) Bounds.Q := by
  intro f hf
  rw [combine_aux d f hf W]
  have e (x : ι → ℝ) := h (fun z => f ((obs (bmat W x)+z)/4)) (by fun_prop)
  simp_rw [e]
  let g := fun u => ∫⁻ y, levy 1 y * f ((u+y)/4)
  have hg : Measurable g := by unfold g levy; fun_prop
  simp only [mul_assoc]
  refine le_trans ?_ (hh (fun u => k*g u) (by fun_prop))
  simp only [mul_left_comm (levy 1 _ * _) k]
  have hP : Measurable Bounds.P := by unfold Bounds.P Bounds.term; fun_prop
  rw [lintegral_const_mul _ (by unfold levy; fun_prop)]
  unfold g
  rw [merge_P hf]
  unfold unitG
  exact le_of_eq (by ac_rfl)

def update (W : Matrix ι ι ℝ) (c : ℝ) := W + block (c/(size ι)^2)

lemma obs_update [Nonempty ι] {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix ι ι ℝ) :
    (A-block (c/(size ι)^2)).PosDef ↔ A.PosDef ∧ obs A ∈ domain c := by
  rw [block_pd (by positivity)]
  refine and_congr_right fun h => ?_
  simp only [domain,Set.mem_setOf_eq, obs_pos h,true_and]
  unfold obs
  rw [div_mul_eq_mul_div,mul_div_assoc]

lemma obs_new {A : Matrix ι ι ℝ} (ha : A.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (hd : obs A ∈ domain c) :
    obs (A-block (c/(size ι)^2)) = unshift c (obs A) := by
  have e : 1-c/(size ι)^2 * mass A⁻¹ = 1-c*obs A := by unfold obs; ring
  rw [obs,block_inv_mass (by positivity) ha (by rw [e]; exact hd.2), e, unshift,
    mul_div_assoc, inv_mul_eq_div, ← obs]

lemma hit_new {A : Matrix ι ι ℝ} (ha : A.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (hd : obs A ∈ domain c) (d : ι → ℝ) :
    √(hit d (A-block (c/(size ι)^2))) = √(hit d A) / √(1-c*obs A) := by
  have e : 1-c/(size ι)^2 * mass A⁻¹ = 1-c*obs A := by unfold obs; ring
  rw [hit, block_inv (by positivity) ha (by rw [e]; exact hd.2), e, dotProduct_smul,
    smul_eq_mul, Real.sqrt_mul (inv_nonneg.mpr hd.2.le), Real.sqrt_inv, inv_mul_eq_div]
  rfl

lemma dens_new [Nonempty ι] {A : Matrix ι ι ℝ} (ha : A.PosDef) {c : ℝ} (hc : 0 ≤ c)
    (hd : obs A ∈ domain c) :
    dens (A-block (c/(size ι)^2)) = dens A * ENNReal.ofReal (boost c (obs A)) := by
  have he : 1-c/(size ι)^2 * mass A⁻¹ = 1-c*obs A := by unfold obs; ring
  have hn : 0 < size ι := by unfold size; positivity
  have hm : mass (A-block (c/(size ι)^2)) = mass A-c := by
    simp only [mass, Matrix.sub_apply, block,of_apply,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change _ - size ι * (size ι * (c / size ι ^ 2)) = _
    field_simp
  rw [dens, if_pos ((obs_update hc A).mpr ⟨ha,hd⟩),dens,if_pos ha,
    block_det ha,he,hm, Real.sqrt_mul ha.det_pos.le, boost,
    ← ENNReal.ofReal_mul (by positivity),div_mul_div_comm,← exp_add,show -(mass A-c)/2 =
      -mass A/2+c/2 by ring]

def tilt (c : ℝ) (f : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  Set.indicator (domain c) fun s => ENNReal.ofReal (boost c s) * f (unshift c s)

lemma tilt_meas (c : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : Measurable (tilt c f) := by
  apply Measurable.indicator
  · unfold boost unshift
    fun_prop
  · exact (measurableSet_Ioi (a:=(0:ℝ))).inter (measurableSet_lt (measurable_const (a:=(0:ℝ))) (show Measurable (fun s : ℝ => 1-c*s) by fun_prop))

lemma tilt_obs [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ) (f : ℝ → ℝ≥0∞) :
    dens (A - block (c/(size ι)^2)) * f (obs (A - block (c/(size ι)^2))) =
      dens A * tilt c f (obs A) := by
  classical
  by_cases h : A.PosDef
  swap
  · simp [dens,obs_update hc,h]
  by_cases hd : obs A ∈ domain c
  swap
  · simp [dens,obs_update hc,hd,tilt]
  rw [dens_new h hc hd, obs_new h hc hd, tilt, indicator_of_mem hd, mul_assoc]

lemma law_update [Nonempty ι] {k : ℝ≥0∞} {W : Matrix ι ι ℝ}
    (h : Law W k) {c : ℝ} (hc : 0 ≤ c) : Law (update W c) k := by
  intro f hf
  have e (v) : bmat (update W c) v = bmat W v - block (c/(size ι)^2) := by
    rw [bmat,update,bmat,sub_add_eq_sub_sub]
  simp_rw [e,tilt_obs hc]
  rw [h _ (tilt_meas _ hf)]
  congr 1
  have hdom : MeasurableSet (domain c) :=
    (measurableSet_Ioi (a:=(0:ℝ))).inter (measurableSet_lt (measurable_const (a:=(0:ℝ))) (show Measurable (fun s : ℝ => 1-c*s) by fun_prop))
  have hid (x : ℝ) : levy 1 x * tilt c f x =
      Set.indicator (domain c) (fun s => levy 1 s * ENNReal.ofReal (boost c s) * f (unshift c s)) x := by
    by_cases hx : x ∈ domain c <;> simp [tilt,hx,mul_assoc]
  simp_rw [hid]
  rw [lintegral_indicator hdom, shift_formula hc (fun s => f (unshift c s)),
    ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem hx,unshift_shift hc hx]
  · simp [hx, levy_nonpos (1:ℝ) (le_of_not_gt hx)]

def tiltW (c : ℝ) (f : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  fun s => ENNReal.ofReal ((√(1-c*s))⁻¹) * tilt c f s

lemma tilt_hit [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℝ)
    (d : ι → ℝ) (f : ℝ → ℝ≥0∞) :
    dens (A - block (c/(size ι)^2)) *
      (ENNReal.ofReal (√(hit d (A - block (c/(size ι)^2)))) * f (obs (A - block (c/(size ι)^2)))) =
    dens A * (ENNReal.ofReal (√(hit d A)) * tiltW c f (obs A)) := by
  classical
  by_cases h : A.PosDef
  swap
  · simp [dens,obs_update hc,h]
  by_cases hd : obs A ∈ domain c
  swap
  · simp [dens,obs_update hc,hd,tiltW,tilt]
  rw [dens_new h hc hd,obs_new h hc hd,hit_new h hc hd,div_eq_mul_inv,
    ENNReal.ofReal_mul (sqrt_nonneg _),tiltW,tilt,indicator_of_mem hd]
  ac_rfl

lemma tilt_int {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ≥0∞) (q : ℝ → ℝ) :
    ∫⁻ s, levy 1 s * ENNReal.ofReal (q (1/s)) * tiltW c f s =
    ∫⁻ y in Ioi 0, levy 1 y *
      (ENNReal.ofReal (q (1/shift c y)) * ENNReal.ofReal ((√(1-c*shift c y))⁻¹) * f y) := by
  let g := fun s => ENNReal.ofReal (q (1/s)) * ENNReal.ofReal ((√(1-c*s))⁻¹) * f (unshift c s)
  have hd : MeasurableSet (domain c) :=
    (measurableSet_Ioi (a:=(0:ℝ))).inter (measurableSet_lt (measurable_const (a:=(0:ℝ))) (show Measurable (fun s : ℝ => 1-c*s) by fun_prop))
  refine Eq.trans ?_ ((shift_formula hc g).trans ?_)
  · rw [← lintegral_indicator hd]
    apply lintegral_congr
    intro s
    by_cases h : s ∈ domain c
    · rw [tiltW, tilt, indicator_of_mem h,indicator_of_mem h]
      unfold g
      ac_rfl
    · simp [h,tiltW,tilt]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  simp only [g,unshift_shift hc (show 0 < y from hy)]

lemma major_update [Nonempty ι] {k : ℝ≥0∞} {W : Matrix ι ι ℝ}
    {d : ι → ℝ} {p q : ℝ → ℝ} (h : Major W d k q)
    {c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hq : ∀ x, 0 ≤ q x)
    (step : ∀ w : ℝ, 0 < w → a * (√w*p w) ≤ √(w+c)*q (w+c)) :
    Major (update W c) d (k*ENNReal.ofReal a) p := by
  intro f hf
  have e (v) : bmat (update W c) v = bmat W v - block (c/(size ι)^2) := by
    rw [bmat,update,bmat,sub_add_eq_sub_sub]
  simp_rw [e,tilt_hit hc]
  have hg : Measurable (tiltW c f) := Measurable.mul (by fun_prop) (tilt_meas _ hf)
  refine le_trans ?_ (h _ hg)
  rw [tilt_int hc,mul_assoc]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_mono
  intro y
  by_cases hy : y ∈ Ioi (0:ℝ)
  swap
  · simp [hy,levy_nonpos 1 (le_of_not_gt hy)]
  rw [indicator_of_mem hy]
  change 0 < y at hy
  have h1 : 1/shift c y = 1/y+c := by unfold shift; field_simp
  have h2 : (√(1-c*shift c y))⁻¹ = √(1/y+c) / √(1/y) := by
    rw [shift_eq hc hy, ← Real.sqrt_div (by positivity), ← Real.sqrt_inv,
      show (1/(1+c*y))⁻¹ = (1/y+c)/(1/y) by field_simp]
  change ENNReal.ofReal a * (levy 1 y * ENNReal.ofReal (p (1/y)) * f y) ≤ _
  rw [h1,h2, ← ENNReal.ofReal_mul (hq _), ← mul_assoc (ENNReal.ofReal a), mul_left_comm (ENNReal.ofReal a),
    ← ENNReal.ofReal_mul ha, ← mul_assoc]
  have e' := step (1/y) (by positivity)
  have le : a*p (1/y) ≤ q (1/y+c)*(√(1/y+c)/√(1/y)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < √(1/y))]
    linarith only [e']
  gcongr

lemma p_est {w : ℝ} (hw : 0 ≤ w) :
    Bounds.P w ≤ 8742*exp (-0.1*w) := by
  have h1 (a z : ℝ) (ha : 1.133 ≤ a) (hz : 0 ≤ z) :
      Bounds.term a z w ≤ z*exp (-0.1*w) := by
    unfold Bounds.term
    apply mul_le_mul_of_nonneg_left _ hz
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by nlinarith) hw)
  unfold Bounds.P
  linarith only [h1 1.133 1000 le_rfl (by norm_num), h1 2.348 1138 (by norm_num) (by norm_num),
    h1 4.976 2184 (by norm_num) (by norm_num), h1 10.215 4420 (by norm_num) (by norm_num)]

lemma step_weak {w c : ℝ} (hw : 0 ≤ w) (hc : 0 ≤ c) (hu : c ≤ 2) :
    0.01 * (√w * Bounds.P w) ≤ √(w+c)*Bounds.Q (w+c) := by
  have hp : 0 < Bounds.P w := by unfold Bounds.P Bounds.term; positivity
  rw [mul_left_comm]
  apply mul_le_mul (Real.sqrt_le_sqrt (by linarith : w ≤ w+c)) _ (by positivity) (sqrt_nonneg _)
  have hv : -0.1*w + -0.2 ≤ -((((1.133+1)/2)^2-1)/2)*(w+c) := by linarith
  have he := Real.exp_le_exp.mpr hv
  rw [Real.exp_add] at he
  have he' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-0.2)) (exp_pos (-0.1*w)).le
  have hl : 0.01*Bounds.P w ≤ Bounds.adjTerm 1.133 1000 (w+c) := by
    unfold Bounds.adjTerm Bounds.term
    linarith only [he,he',p_est hw,exp_pos (-0.1*w)]
  apply hl.trans
  unfold Bounds.Q Bounds.adjTerm Bounds.term
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply le_add_of_le_of_nonneg _ (by positivity)
  exact le_add_of_nonneg_right (by positivity)

lemma levy_unit (f : ℝ → ℝ≥0∞) :
    ∫⁻ v in Ioi 0, scl 0 v * f (1/v) = ∫⁻ y, levy 1 y * f y := by
  have hd (x : ℝ) (hx : x ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun z => 1/z) (-1/x^2) (Ioi 0) x := by
    change 0 < x at hx
    simpa using ((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) hx.ne').hasDerivWithinAt (s:=Ioi 0)
  have inj : InjOn (fun x : ℝ => 1/x) (Ioi 0) := by
    intro x _ y _ h
    simpa using h
  have e := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd inj
    (fun v => scl 0 v * f (1/v))
  rw [inv_pos_image _ one_pos] at e
  rw [e, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ioi (0:ℝ)
  swap
  · simp [hx,levy_nonpos 1 (le_of_not_gt hx)]
  rw [indicator_of_mem hx, ← mul_assoc, one_div, one_div, inv_inv]
  change 0 < x at hx
  congr 1
  rw [scl, levy, neg_div, abs_neg, abs_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,add_zero,Real.sqrt_inv,
    one_pow,one_mul,show -x⁻¹/2 = -1/(2*x) by ring]
  field_simp
  rw [Real.sq_sqrt hx.le]

lemma law_one {ι : Type} [inst : Fintype ι] [DecidableEq ι] [Unique ι] :
    @Law ι inst _ (0 : Matrix ι ι ℝ) 1 := by
  have hi : inst = Unique.fintype := Subsingleton.elim _ _
  subst inst
  intro f hf
  have h := (volume_preserving_funUnique ι ℝ).symm
  refine (h.lintegral_map_equiv (fun v => dens (bmat 0 v) * f (obs (bmat 0 v)))).trans ?_
  rw [one_mul, ← levy_unit, ← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro x
  change dens (bmat 0 (fun _ : ι => x)) * f (obs (bmat 0 (fun _ : ι => x))) = _
  have hm : mass (Matrix.diagonal (fun _ : ι => x)) = x := by simp [mass,Fintype.sum_unique]
  have hp : (Matrix.diagonal (fun _ : ι => x)).PosDef ↔ 0 < x := by
    simp [Matrix.posDef_diagonal_iff]
  rw [bmat, sub_zero, dens]
  by_cases hx : 0 < x
  · rw [if_pos (hp.mpr hx), indicator_of_mem (show x ∈ Ioi 0 from hx), hm, det_unique, diagonal_apply_eq]
    have he : obs (Matrix.diagonal (fun _ : ι => x)) = 1/x := by
      simp [obs, inv_diagonal, size, mass, Fintype.sum_unique, Ring.inverse_eq_inv]
    rw [he]
    simp [scl]
  · rw [if_neg (mt hp.mp hx), indicator_of_notMem (show x ∉ Ioi 0 from hx), zero_mul]

def initMark (ι : Type) [Fintype ι] : ι → ℝ := fun _ => 1/(size ι)^2

lemma hit_init (A : Matrix ι ι ℝ) : hit (initMark ι) A = obs A := by
  simp only [hit,initMark,dotProduct, ← Finset.mul_sum,obs, mass_eq]
  ring

lemma p_control {w : ℝ} (hw : 0 < w) :
    (0.00001:ℝ)*Bounds.P w ≤ √(1/w) := by
  have h2 := p_est hw.le
  refine (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤0.00001)).trans ?_
  rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ hw, mul_pow, mul_pow, sq (exp _),
    ← Real.exp_add, show (-0.1:ℝ)*w + -0.1*w = -(0.2*w) by ring, exp_neg]
  field_simp
  linarith [Real.add_one_le_exp (0.2*w)]

lemma major_init {W : Matrix ι ι ℝ} {k : ℝ≥0∞} (h : Law W k) :
    Major W (initMark ι) (k * ENNReal.ofReal 0.00001) Bounds.P := by
  intro f hf
  simp_rw [hit_init]
  rw [h (fun y => ENNReal.ofReal (√y) * f y) (by fun_prop), mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono fun y => ?_) _
  rcases le_or_gt y 0 with hy | hy
  · simp [levy_nonpos 1 hy]
  have h' := p_control (show 0 < 1/y by positivity)
  rw [one_div_one_div] at h'
  have he := ENNReal.ofReal_le_ofReal h'
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 0.00001)] at he
  exact le_trans (le_of_eq (by ac_rfl))
    (mul_le_mul_right (mul_le_mul_left he _) _)

variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma mass_perm (e : ι ≃ κ) (A : Matrix κ κ ℝ) :
    mass (A.submatrix e e) = mass A := by
  unfold mass
  rw [← e.sum_comp (fun i => ∑ j, A i j)]
  exact Finset.sum_congr rfl fun i _ => e.sum_comp (A (e i))

lemma dens_perm (e : ι ≃ κ) (A : Matrix κ κ ℝ) :
    dens (A.submatrix e e) = dens A := by
  have hp : (A.submatrix e e).PosDef ↔ A.PosDef := by
    refine ⟨fun h => ?_,fun h => h.submatrix e.injective⟩
    simpa [submatrix_submatrix] using h.submatrix e.symm.injective
  by_cases hx : A.PosDef
  · rw [dens,if_pos (hp.mpr hx),dens,if_pos hx,mass_perm,det_submatrix_equiv_self]
  · rw [dens_simp (mt hp.mp hx),dens_simp hx]

lemma hit_perm (e : ι ≃ κ) (A : Matrix κ κ ℝ) (d : κ → ℝ) :
    hit (d ∘ e) (A.submatrix e e) = hit d A := by
  rw [hit, inv_submatrix_equiv, submatrix_mulVec_equiv,hit]
  change (∑ i, d (e i) * (A⁻¹ *ᵥ 1) (e i)) = _
  exact e.sum_comp (fun i => d i * (A⁻¹ *ᵥ 1) i)

lemma obs_perm (e : ι ≃ κ) (A : Matrix κ κ ℝ) :
    obs (A.submatrix e e) = obs A := by
  rw [obs, inv_submatrix_equiv,mass_perm,obs,size,Fintype.card_congr e]
  rfl

lemma perm_integral (e : ι ≃ κ) (W : Matrix κ κ ℝ) (F : Matrix ι ι ℝ → ℝ≥0∞) :
    (∫⁻ v, F (bmat (W.submatrix e e) v)) =
      ∫⁻ v, F ((bmat W v).submatrix e e) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e.symm
  rw [h.lintegral_map_equiv]
  refine lintegral_congr fun v => congrArg F ?_
  ext i j
  simp [bmat,diagonal_apply,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,eq_rec_constant]

lemma Law.perm (e : ι ≃ κ) {W : Matrix κ κ ℝ} {k : ℝ≥0∞} (h : Law W k) :
    Law (W.submatrix e e) k := by
  intro f hf
  rw [perm_integral e W (fun A => dens A * f (obs A))]
  simp_rw [dens_perm,obs_perm]
  exact h f hf

lemma Major.perm (e : ι ≃ κ) {W : Matrix κ κ ℝ} {k : ℝ≥0∞} {d : κ → ℝ}
    {p : ℝ → ℝ} (h : Major W d k p) : Major (W.submatrix e e) (d ∘ e) k p := by
  intro f hf
  rw [perm_integral e W (fun A => dens A * (ENNReal.ofReal (√(hit (d ∘ e) A)) * f (obs A)))]
  simp_rw [dens_perm,obs_perm,hit_perm]
  exact h f hf

lemma unitG_pos : 0 < unitG := ENNReal.ofReal_pos.mpr (by positivity)

def Good (W : Matrix ι ι ℝ) :=
  ∃ k : ℝ≥0∞, 0 < k ∧ k ≠ ⊤ ∧ Law W k

def Strong (W : Matrix ι ι ℝ) (o : ι) (a : ℝ) :=
  ∃ (k : ℝ≥0∞) (d : ι → ℝ), 0 < k ∧ k ≠ ⊤ ∧ Law W k ∧
    (∀ j, 0.01*d j ≤ W o j) ∧ Major W d (k*ENNReal.ofReal a) Bounds.P

lemma good_zero (ι : Type) [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : Fintype.card ι = 2^n) :
    Good (0 : Matrix ι ι ℝ) := by
  induction n generalizing ι with
  | zero =>
    obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp (by simpa using hn)
    letI : Unique ι := ⟨⟨i⟩,hi⟩
    exact ⟨1,one_pos,ENNReal.one_ne_top,law_one⟩
  | succ n ih =>
    let κ := Fin (2^n)
    obtain ⟨k,hk,hf,h⟩ := ih κ (Fintype.card_fin _)
    let e : ι ≃ κ ⊕ κ := Fintype.equivOfCardEq (by simp [κ,hn,pow_succ,mul_two])
    have he : (pair (0 : Matrix κ κ ℝ) 0).submatrix e e = 0 := by
      ext i j
      simp only [submatrix_apply,Matrix.zero_apply]
      cases e i <;> cases e j <;> rfl
    rw [← he]
    exact ⟨_,ENNReal.mul_pos_iff.mpr ⟨ENNReal.mul_pos_iff.mpr ⟨hk,hk⟩,unitG_pos⟩, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hf hf) ENNReal.ofReal_ne_top,h.pair.perm e⟩

lemma strong_init [Nonempty ι] (o : ι) {n : ℕ} (hn : Fintype.card ι = 2^n)
    {c : ℝ} (hc : 0.01 ≤ c) :
    Strong (block (c/(size ι)^2)) o 0.00001 := by
  obtain ⟨k,hk,hf,h⟩ := good_zero ι hn
  have hl := law_update h (show 0 ≤ c by linarith)
  rw [update,zero_add] at hl
  refine ⟨k,initMark ι,hk,hf,hl,fun j => ?_,major_init hl⟩
  change 0.01*(1/(size ι)^2) ≤ c/(size ι)^2
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right hc (sq_nonneg _)

lemma Strong.perm (e : ι ≃ κ) {W : Matrix κ κ ℝ} {o : ι} {a : ℝ}
    (h : Strong W (e o) a) : Strong (W.submatrix e e) o a := by
  obtain ⟨k,d,hk,hf,l,hd,g⟩ := h
  exact ⟨k,d ∘ e,hk,hf,l.perm e,fun j => hd (e j),g.perm e⟩

lemma Strong.grow [Nonempty ι] {W : Matrix ι ι ℝ} {o : ι} {a c t : ℝ}
    (h : Strong W o a) (ha : 0 ≤ a) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hs : ∀ w : ℝ, 0 < w → t * (√w*Bounds.P w) ≤ √(w+c)*Bounds.Q (w+c)) :
    Strong (update (pair W W) c) (Sum.inl o) (a*t) := by
  obtain ⟨k,d,hk,hf,l,hd,g⟩ := h
  refine ⟨k*k*unitG,Sum.elim d 0,ENNReal.mul_pos_iff.mpr ⟨ENNReal.mul_pos_iff.mpr ⟨hk,hk⟩,unitG_pos⟩, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hf hf) ENNReal.ofReal_ne_top,law_update l.pair hc,?_,?_⟩
  · intro j
    rw [update,Matrix.add_apply]
    refine le_add_of_le_of_nonneg ?_ (by change 0 ≤ c / _; positivity)
    cases j with
    | inl i => exact hd i
    | inr i => exact (mul_zero (0.01:ℝ)).le
  · have h' := major_update (Major.pair l g) hc ht
      (fun x => (show 0 < Bounds.Q x by unfold Bounds.Q Bounds.adjTerm Bounds.term; positivity).le) hs
    rw [ENNReal.ofReal_mul ha]
    convert h' using 1
    ac_rfl

def damp (t y : ℝ) := ENNReal.ofReal (exp (-(t^2/2)*y))

lemma vz_repr [Nonempty ι] {W J : Matrix ι ι ℝ} {b : ℝ} (o : ι)
    (hw : ∀ i j, 0 ≤ W i j) (hj : ∀ i j, 0 ≤ J i j) (hb : 0 < b) :
    ENNReal.ofReal (volumeZ W J b o) =
      ∫⁻ v, dens (bmat W v) * (ENNReal.ofReal (amp J (bmat W v)⁻¹ o) *
        damp (b*size ι) (obs (bmat W v))) := by
  rw [volumeZ, ENNReal.ofReal_mul (exp_pos _).le,
    ofReal_integral_eq_lintegral_ofReal (ff_int o hw hj hb) (ae_of_all _ (ff_nn _ _ _ _)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  unfold bmat dens ff factor
  by_cases h : (Matrix.diagonal v-W).PosDef
  swap
  · simp [h]
  rw [if_pos h, if_pos h, env_eq hw v h,damp,obs]
  have hn : 0 < size ι := by unfold size; positivity
  have eq (x : ℝ) : -((b * size ι)^2/2)*(x / size ι^2) = -(b^2/2)*x := by field_simp
  rw [eq, ← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (show 0 ≤ amp J _ o from sqrt_nonneg _),
    ← ENNReal.ofReal_mul (by positivity),mass_sub_diag,
    show -((∑ i, v i) - mass W)/2 = mass W/2 + (-(∑ i, v i)/2) by ring,exp_add]
  congr 1
  ring

lemma damp_meas (t : ℝ) : Measurable (damp t) := by unfold damp; fun_prop

lemma levy_laplace (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ y, levy 1 y * damp t y = unitG * ENNReal.ofReal (exp (-t)) := by
  rw [← levy_unit,unitG,← scalar_weight ht, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  unfold scl damp
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add,← exp_add]
  congr 3
  ring

lemma vz_den [Nonempty ι] {W : Matrix ι ι ℝ} {k : ℝ≥0∞} {b : ℝ} (o : ι)
    (hw : ∀ i j, 0 ≤ W i j) (hb : 0 < b) (l : Law W k) :
    ENNReal.ofReal (volumeZ W 0 b o) = k * (unitG * ENNReal.ofReal (exp (-(b*size ι)))) := by
  rw [vz_repr o hw (by simp) hb]
  simp only [amp,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,
    Real.sqrt_one,ENNReal.ofReal_one,one_mul]
  rw [l _ (damp_meas _), levy_laplace _ (by unfold size; positivity)]

def smallI := ∫⁻ y, levy 1 y * ENNReal.ofReal (Bounds.P (1/y)) * damp 2 y

lemma smallI_pos : 0 < smallI := by
  have hm : Measurable (fun y => levy 1 y * ENNReal.ofReal (Bounds.P (1/y)) * damp 2 y) := by
    unfold levy Bounds.P Bounds.term damp
    fun_prop
  rw [smallI,lintegral_pos_iff_support hm]
  apply lt_of_lt_of_le (show 0 < volume (Ioi (0:ℝ)) by simp)
  apply measure_mono
  intro y hy
  change 0 < y at hy
  rw [Function.mem_support]
  unfold levy Bounds.P Bounds.term damp
  positivity

lemma amp_hit {W : Matrix ι ι ℝ} {d : ι → ℝ} {o : ι} {v : ι → ℝ}
    (hw : ∀ i j, 0 ≤ W i j) (hd : ∀ j, 0.01*d j ≤ W o j)
    (hp : (bmat W v).PosDef) : √0.01 * √(hit d (bmat W v)) ≤ amp W (bmat W v)⁻¹ o := by
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 0.01)]
  apply Real.sqrt_le_sqrt
  simp only [hit,dotProduct,mulVec, Pi.one_apply,mul_one,Finset.mul_sum]
  apply le_add_of_nonneg_of_le zero_le_one
  apply Finset.sum_le_sum
  intro j _
  simp only [← Finset.mul_sum, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd j)
    (Finset.sum_nonneg fun i _ => inv_entry hp (off hw v) j i)

lemma vz_num [Nonempty ι] {W : Matrix ι ι ℝ} {d : ι → ℝ} {o : ι} {b : ℝ} {k : ℝ≥0∞}
    (hw : ∀ i j, 0 ≤ W i j) (hb : 0 < b) (hu : b*size ι ≤ 2)
    (hd : ∀ j, 0.01*d j ≤ W o j) (g : Major W d k Bounds.P) :
    ENNReal.ofReal (√0.01) * (k * smallI) ≤ ENNReal.ofReal (volumeZ W W b o) := by
  have ht : 0 ≤ b * size ι := by unfold size; positivity
  have he : smallI ≤ ∫⁻ y, levy 1 y * ENNReal.ofReal (Bounds.P (1/y)) * damp (b*size ι) y := by
    apply lintegral_mono
    intro y
    rcases le_or_gt y 0 with hy|hy
    · simp [levy_nonpos 1 hy]
    apply mul_le_mul_right
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by nlinarith) hy.le
  refine le_trans (mul_le_mul_right ((mul_le_mul_right he k).trans (g _ (damp_meas _))) _) ?_
  rw [vz_repr o hw hw hb,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  by_cases hp : (bmat W v).PosDef
  swap
  · simp [dens_simp hp]
  dsimp only
  rw [mul_left_comm,← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (sqrt_nonneg _)]
  exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (amp_hit hw hd hp)) _) _

def cSigma := √0.01 * (min smallI 1).toReal / √(2*π)

lemma cSigma_pos : 0 < cSigma := by
  have h := lt_min smallI_pos (one_pos : (0:ℝ≥0∞) < 1)
  have h' := ENNReal.toReal_pos h.ne' (ne_of_lt ((min_le_right smallI 1).trans_lt ENNReal.one_lt_top))
  unfold cSigma
  positivity

lemma ratio [Nonempty ι] {W : Matrix ι ι ℝ} {o : ι} {a b : ℝ}
    (hw : ∀ i j, 0 ≤ W i j) (hb : 0 < b) (hu : b*size ι ≤ 2) (ha : 0 < a)
    (h : Strong W o a) :
    0 < volumeZ W 0 b o ∧ cSigma*a ≤ volumeZ W W b o / volumeZ W 0 b o := by
  obtain ⟨k,d,hk,hf,l,hd,g⟩ := h
  have hD := vz_den o hw hb l
  have hD' : 0 < volumeZ W 0 b o := by
    rw [← ENNReal.ofReal_pos,hD]
    exact ENNReal.mul_pos_iff.mpr ⟨hk, ENNReal.mul_pos_iff.mpr ⟨unitG_pos, ENNReal.ofReal_pos.mpr (exp_pos _)⟩⟩
  refine ⟨hD', (le_div_iff₀ hD').mpr ?_⟩
  have hn : 0 ≤ volumeZ W W b o :=
    mul_nonneg (exp_pos _).le (integral_nonneg (ff_nn W W b o))
  rw [← ENNReal.ofReal_le_ofReal_iff hn, ENNReal.ofReal_mul (mul_pos cSigma_pos ha).le,hD]
  have he : ENNReal.ofReal (exp (-(b*size ι))) ≤ 1 := by
    rw [ENNReal.ofReal_le_one]
    exact Real.exp_le_one_iff.mpr (by unfold size; exact neg_nonpos.mpr (by positivity))
  refine le_trans (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right he unitG) k) _) ?_
  rw [mul_one,mul_left_comm _ k,← mul_assoc _ _ unitG]
  have eq : ENNReal.ofReal (cSigma*a)*unitG =
      ENNReal.ofReal (√0.01)*ENNReal.ofReal a * min smallI 1 := by
    rw [unitG,← ENNReal.ofReal_mul (mul_pos cSigma_pos ha).le,cSigma,
      mul_right_comm, div_mul_cancel₀ _ (by positivity),mul_right_comm,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (ne_of_lt ((min_le_right smallI 1).trans_lt ENNReal.one_lt_top))]
  refine le_trans ?_ (vz_num hw hb hu hd g)
  rw [mul_assoc,eq]
  exact le_trans (mul_le_mul_right (mul_le_mul_right (min_le_left smallI 1) _) k)
    (le_of_eq (by ac_rfl))

end Cone
open Cone

lemma card_base (d : ℕ) : Fintype.card (Base d) = 2^d := by simp [Base,ZMod.card]
lemma card_fiber (d : ℕ) : Fintype.card (Fiber d) = 2^(2*d+2) := card_base _
lemma size_base (d : ℕ) : size (Base d) = 2^d := by simp [size,card_base]
lemma size_prod (d : ℕ) (ι : Type) [Fintype ι] :
    size (Base d × ι) = 2^d * size ι := by simp [size,card_base]

def consB {d : ℕ} (b : ZMod 2) (x : Base d) : Base (d+1) := Fin.cons b x

def joinB (d : ℕ) : Base d ⊕ Base d ≃ Base (d+1) where
  toFun := Sum.elim (consB 0) (consB 1)
  invFun x := if x 0 = 0 then Sum.inl (Fin.tail x) else Sum.inr (Fin.tail x)
  left_inv := by rintro (x|x) <;> simp [consB]
  right_inv := by
    intro x
    have he : x 0 = 0 ∨ x 0 = 1 := by generalize x 0 = a; revert a; decide
    rcases he with he|he <;> simp [he,consB] <;> rw [← he] <;> exact Fin.cons_self_tail x

def joinV (d : ℕ) (ι : Type) : (Base d × ι) ⊕ (Base d × ι) ≃ Base (d+1) × ι :=
  (Equiv.sumProdDistrib (Base d) (Base d) ι).symm.trans ((joinB d).prodCongr (Equiv.refl ι))

lemma joinV_l {d : ℕ} {ι : Type} (x : Base d × ι) :
    joinV d ι (Sum.inl x) = (consB 0 x.1,x.2) := rfl
lemma joinV_r {d : ℕ} {ι : Type} (x : Base d × ι) :
    joinV d ι (Sum.inr x) = (consB 1 x.1,x.2) := rfl

lemma zero_cons (d : ℕ) : consB 0 (0 : Base d) = 0 := by
  ext i
  cases i using Fin.cases <;> simp [consB]

lemma proj_cons {d : ℕ} (x y : Base d) (b c : ZMod 2) :
    proj (d+1) (consB b x-consB c y) =
      (if b = c then proj d (x-y) else 0) + (-1:ℝ)^(d+1)/2^(d+1) := by
  have ht : Fin.tail (consB b x-consB c y) = x-y := by ext i; simp [Fin.tail,consB]
  rw [proj, ht]
  simp [consB,sub_eq_zero]

def pmod (d : ℕ) (a : ℝ) (x : Base d) := proj d x + (-1:ℝ)^d*(a-1)/2^d

lemma mod_cons {d : ℕ} (a : ℝ) (x y : Base d) (b c : ZMod 2) :
    pmod (d+1) a (consB b x - consB c y) =
    if b = c then pmod d (1-a/2) (x-y) else (-1:ℝ)^(d+1)*a/2^(d+1) := by
  simp only [pmod,proj_cons,pow_succ]
  split <;> ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Wmod (d : ℕ) (ι : Type) [Fintype ι] (q a : ℝ) :
    Matrix (Base d × ι) (Base d × ι) ℝ := Matrix.of fun x y =>
    q * (pmod d a (x.1-y.1)^2 - ((1-a)/2^d)^2)/(size ι)^2

lemma Wmod_zero (q a : ℝ) : Wmod 0 ι q a =
    block (q*(2*a-1)/(size (Base 0 × ι))^2) := by
  ext i j
  simp only [Wmod, block, of_apply, pmod,proj,size_prod,pow_zero]
  ring

lemma Wmod_step (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (q a : ℝ) :
    (Wmod (d+1) ι q a).submatrix (joinV d ι) (joinV d ι) =
      update (pair (Wmod d ι q (1-a/2)) (Wmod d ι q (1-a/2))) (q*(2*a-1)) := by
  have he : ((-1:ℝ)^(d+1))^2 = 1 := by rw [← pow_mul,mul_comm, pow_mul]; norm_num
  ext i j
  cases i <;> cases j <;>
    simp [submatrix_apply,joinV_l,joinV_r,update,block,pair,Wmod,mod_cons,
      size_pair,size_prod,div_pow,mul_pow,he] <;> ring

def coeff : ℕ → ℝ
  | 0 => 1
  | n+1 => 1-coeff n/2

lemma coeff_bounds (n : ℕ) : 1/2 ≤ coeff n ∧ coeff n ≤ 1 := by
  induction n with
  | zero => norm_num [coeff]
  | succ n h => rw [coeff]; constructor <;> linarith

lemma coeff_late {n : ℕ} (hn : 10 ≤ n) :
    0.665 ≤ coeff n ∧ coeff n ≤ 0.67 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [coeff]
  | succ n _ ih => rw [coeff]; constructor <;> linarith

def rate (d j : ℕ) : ℝ := 0.00001 * 1.242^d * (0.01/1.242)^(10-j)

lemma rate_pos (d j : ℕ) : 0 < rate d j := by unfold rate; positivity

lemma coeff_main {q : ℝ} (hq : 0.219 ≤ q) (hu : q ≤ 2) {j : ℕ} (hj : 10 ≤ j) :
    0.072 ≤ q*(2*coeff j-1) ∧ q*(2*coeff j-1) ≤ 0.7 := by
  obtain ⟨h1,h2⟩ := coeff_late hj
  constructor
  · nlinarith
  · nlinarith

lemma Wmod_bound [Nonempty ι] (o : ι) {q : ℝ} (hq : 0.219 ≤ q) (hu : q ≤ 2)
    {n : ℕ} (hn : Fintype.card ι = 2^n)
    (d j : ℕ) (h : 10 ≤ d+j) :
    Strong (Wmod d ι q (coeff j)) (0,o) (rate d j) := by
  induction d generalizing j with
  | zero =>
    have hj : 10 ≤ j := by omega
    rw [Wmod_zero,rate,Nat.sub_eq_zero_of_le hj,pow_zero,pow_zero,mul_one,mul_one]
    exact strong_init _ (n:=n) (by simp [card_base,hn])
      (le_trans (by norm_num) (coeff_main hq hu hj).1)
  | succ d ih =>
    have h0 := ih (j+1) (by omega)
    rw [coeff] at h0
    have he : (joinV d ι).symm (0,o) = Sum.inl (0,o) := by
      rw [Equiv.symm_apply_eq,joinV_l,zero_cons]
    suffices hs : Strong ((Wmod (d+1) ι q (coeff j)).submatrix (joinV d ι) (joinV d ι))
        ((joinV d ι).symm (0,o)) (rate (d+1) j) by
      simpa [submatrix_submatrix] using Strong.perm (joinV d ι).symm hs
    rw [Wmod_step,he]
    by_cases hj : 10 ≤ j
    · obtain ⟨hl,hh⟩ := coeff_main hq hu hj
      have h' : rate (d+1) j = rate d (j+1)*1.242 := by
        simp only [rate,Nat.sub_eq_zero_of_le hj,Nat.sub_eq_zero_of_le (by omega : 10 ≤ j+1),
          pow_succ,pow_zero]; ring
      rw [h']
      exact h0.grow (rate_pos _ _).le (by linarith) (by norm_num)
        fun w hw => Bounds.step hw.le hl hh
    · obtain ⟨hl,hh⟩ := coeff_bounds j
      have h' : rate (d+1) j = rate d (j+1)*0.01 := by
        unfold rate
        rw [show 10-j = 10-(j+1)+1 by omega,pow_succ,pow_succ]
        ring
      rw [h']
      have hc : 0 ≤ q*(2*coeff j-1) := mul_nonneg (by linarith) (by linarith)
      have hc' : q*(2*coeff j-1) ≤ 2 := by nlinarith
      exact h0.grow (rate_pos _ _).le hc (by norm_num) fun w hw => step_weak hw.le hc hc'

def lifted (d : ℕ) : RealMatrix (Size d) := Matrix.of fun i j =>
  proj d (((index d).symm i).1-((index d).symm j).1)/size (Fiber d)

def rawW (d : ℕ) (q : ℝ) : RealMatrix (Size d) := Matrix.of fun i j =>
  q * lifted d i j ^ 2

lemma raw_bound {q : ℝ} (hq : 0.219 ≤ q) (hu : q ≤ 2) {d : ℕ} (hd : 10 ≤ d) :
    Strong (rawW d q) (origin d) (rate d 0) := by
  have h := Wmod_bound (0 : Fiber d) hq hu (card_fiber d) d 0 hd
  have he : rawW d q = (Wmod d (Fiber d) q (coeff 0)).submatrix (index d).symm (index d).symm := by
    ext i j
    simp [rawW,lifted,Wmod,coeff,pmod,div_pow,mul_div_assoc]
  rw [he]
  apply Strong.perm
  rw [origin,Equiv.symm_apply_apply]
  exact h

lemma base_sum {M : Type} [AddCommMonoid M] {d : ℕ} (f : Base (d+1) → M) :
    ∑ x, f x = (∑ x, f (consB 0 x)) + ∑ x, f (consB 1 x) := by
  rw [← (joinB d).sum_comp f, Fintype.sum_sum_type]
  rfl

lemma base_cases {d : ℕ} (x : Base (d+1)) :
    ∃ (b : ZMod 2) (y : Base d), x = consB b y :=
  ⟨x 0,Fin.tail x,(Fin.cons_self_tail x).symm⟩

lemma bit_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide

lemma proj_symm {d : ℕ} (x y : Base d) : proj d (x-y) = proj d (y-x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨b,x,rfl⟩ := base_cases x
    obtain ⟨c,y,rfl⟩ := base_cases y
    rw [proj_cons,proj_cons,ih x y]
    simp only [eq_comm (a:=b) (b:=c)]

lemma proj_sum {d : ℕ} (x : Base d) :
    ∑ y, proj d (x-y) = (1+(-1:ℝ)^d)/2 := by
  induction d with
  | zero => simp [proj]
  | succ d ih =>
    obtain ⟨b,x,rfl⟩ := base_cases x
    rw [base_sum]
    rcases bit_cases b with rfl|rfl <;>
      simp [proj_cons, Finset.sum_add_distrib,ih,card_base,pow_succ] <;> field_simp <;> ring

lemma proj_sum' {d : ℕ} (x : Base d) :
    ∑ y, proj d (y-x) = (1+(-1:ℝ)^d)/2 := by
  simp_rw [fun y => proj_symm y x]
  exact proj_sum x

lemma proj_square {d : ℕ} (x y : Base d) :
    ∑ z, proj d (x-z)*proj d (z-y) = proj d (x-y) := by
  induction d with
  | zero => simp [proj,card_base]
  | succ d ih =>
    obtain ⟨b,x,rfl⟩ := base_cases x
    obtain ⟨c,y,rfl⟩ := base_cases y
    rw [base_sum]
    have he : ((-1:ℝ)^d)^2 = 1 := by rw [← pow_mul,mul_comm, pow_mul]; norm_num
    rcases bit_cases b with rfl|rfl <;> rcases bit_cases c with rfl|rfl <;>
      simp [proj_cons,add_mul,mul_add,Finset.sum_add_distrib, ← Finset.mul_sum,← Finset.sum_mul,
        ih,proj_sum,proj_sum',card_base,pow_succ] <;> field_simp <;> ring_nf <;> simp [he] <;> ring

lemma proj_rowsq {d : ℕ} (x : Base d) : ∑ y, proj d (x-y)^2 = proj d 0 := by
  simpa only [fun z => proj_symm z x,sub_self, sq] using proj_square x x

lemma proj_diag_bounds (d : ℕ) : 1/2 ≤ proj d 0 ∧ proj d 0 ≤ 1 := by
  have e (n : ℕ) : proj n 0 = (2+(-1:ℝ)^n/2^n)/3 := by
    induction n with
    | zero => norm_num [proj]
    | succ n ih =>
      have he : Fin.tail (0 : Base (n+1)) = 0 := rfl
      rw [proj,he,Pi.zero_apply,if_pos rfl,ih,pow_succ,pow_succ]
      ring
  rw [e]
  cases d with
  | zero => norm_num
  | succ d =>
    have hx : |(-1:ℝ)^(d+1)/2^(d+1)| ≤ 1/2 := by
      rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num)
        (by rw [pow_succ]; linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=d)])
    constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]

lemma proj_off {d : ℕ} {x : Base d} (hx : x ≠ 0) : |proj d x| ≤ 1/2 := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({0,x} : Finset (Base d)))
    (f:=fun y => proj d (x-y)^2) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair (Ne.symm hx), sub_zero,sub_self,proj_rowsq] at hs
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (proj d 0-1/2)]

lemma proj_int {d : ℕ} (x : Base d) : ∃ z : ℤ, proj d x * 2^d = (z : ℝ) := by
  induction d with
  | zero => exact ⟨1, by norm_num [proj]⟩
  | succ d ih =>
    rw [proj, add_mul, div_mul_cancel₀ _ (by positivity)]
    split
    · obtain ⟨z,hz⟩ := ih (Fin.tail x)
      exact ⟨z*2+(-1)^(d+1),by push_cast; rw [pow_succ (2:ℝ),← mul_assoc,hz]⟩
    · exact ⟨(-1)^(d+1),by push_cast; ring⟩

lemma count_eq {d : ℕ} {x : Base d} (hx : x ≠ 0) :
    (count x : ℝ) = (1+proj d x)*2^d := by
  obtain ⟨z,hz⟩ := proj_int x
  have he : (1+proj d x)*2^d = (((2:ℤ)^d+z:ℤ):ℝ) := by push_cast; rw [add_mul,one_mul,hz]
  have hn : 0 ≤ (2:ℤ)^d+z := by
    have hg : 0 ≤ (1+proj d x)*2^d :=
      mul_nonneg (by linarith [(abs_le.mp (proj_off hx)).1]) (by positivity)
    rw [he] at hg
    exact_mod_cast hg
  have hf : (1+proj d x)*2^d = (((2:ℤ)^d+z).toNat:ℝ) := by
    rw [he,← Int.cast_natCast,Int.toNat_of_nonneg hn]
  rw [count,hf,Nat.floor_natCast]

lemma count_bounds {d : ℕ} {x : Base d} (hx : x ≠ 0) :
    0 < count x ∧ count x ≤ Fintype.card (Fiber d) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (proj_off hx)
  constructor
  · have h : (0:ℝ) < (count x:ℝ) := by rw [count_eq hx]; exact mul_pos (by linarith) (by positivity)
    exact_mod_cast h
  · have h : (count x:ℝ) ≤ 2^(2*d+2) := by
      rw [count_eq hx,pow_add, mul_comm 2 d, pow_mul]
      nlinarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=d)]
    rw [card_fiber]
    exact_mod_cast h

lemma subrev {d : ℕ} (x y : Base d) : x-y = y-x := by
  ext i
  exact (show ∀ x y : ZMod 2, x-y = y-x by decide) (x i) (y i)

lemma rank_zero (d : ℕ) : (rank d 0).val = 0 := by simp [rank]

lemma allowed_iff {d : ℕ} (x : Base d) (u : Fiber d) :
    allowed (x,u) ↔ x = 0 ∨ (rank d u).val < count x := by
  constructor
  · rintro (h|h|h)
    · exact Or.inl h
    · by_cases hx : x = 0
      · exact Or.inl hx
      change u = 0 at h
      rw [h,rank_zero]
      exact Or.inr (count_bounds hx).1
    · exact Or.inr h
  rintro (h|h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

open Classical in
def lap (d : ℕ) := (graph d).lapMatrix ℂ

def bp {d : ℕ} (i : Fin (Size d)) := ((index d).symm i).1
def fp {d : ℕ} (i : Fin (Size d)) := ((index d).symm i).2
def atV {d : ℕ} (x : Base d) (s : Fiber d) := index d (x,s)

lemma ind_sum {d : ℕ} {M : Type} [AddCommMonoid M] (f : Fin (Size d) → M) :
    ∑ i, f i = ∑ x : Base d, ∑ s : Fiber d, f (atV x s) := by
  rw [← (index d).sum_comp f,Fintype.sum_prod_type]
  rfl

lemma adj_at {d : ℕ} (x y : Base d) (s u : Fiber d) :
    (graph d).Adj (atV x s) (atV y u) ↔
      (x,s) ≠ (y,u) ∧ (x = y ∨ (rank d (s-u)).val < count (x-y)) := by
  have e : (y,u) - (x,s) = (x-y,s-u) := Prod.ext (subrev y x) (subrev u s)
  simp only [graph,atV,(index d).injective.ne_iff,Equiv.symm_apply_apply,e]
  change (_ ∧ (allowed (x-y,s-u) ∨ allowed (x-y,s-u))) ↔ _
  rw [or_self, allowed_iff,sub_eq_zero]

open Classical in
lemma lap_at {d : ℕ} (z : Fin (Size d) → ℂ) (x : Base d) (s : Fiber d) :
    (lap d *ᵥ z) (atV x s) = ∑ y : Base d, ∑ u : Fiber d,
      if x = y ∨ (rank d (s-u)).val < count (x-y) then z (atV x s) - z (atV y u) else 0 := by
  let G := graph d
  have h (i : Fin (Size d)) :
      (lap d *ᵥ z) i = ∑ j, if G.Adj i j then z i-z j else 0 := by
    rw [lap, SimpleGraph.lapMatrix_mulVec_apply, ← Finset.sum_filter]
    have e : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by ext j; simp
    rw [e,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree]
  rw [h,ind_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
  simp only [G,adj_at]
  by_cases he : (x,s) = (y,u)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp
  · simp [he]

lemma rank_sum {d : ℕ} (s : Fiber d) (k : ℕ) (hk : k ≤ Fintype.card (Fiber d)) (z : ℂ) :
    (∑ u, if (rank d (s-u)).val < k then z else 0) = k*z := by
  let n := Fintype.card (Fiber d)
  let e := (Equiv.subLeft s).trans (rank d)
  have h := e.sum_comp (fun i => if i.val < k then z else 0)
  refine h.trans ?_
  rcases hk.eq_or_lt with hk|hk
  · subst k
    simp only [Fin.isLt,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  let j : Fin n := ⟨k,hk⟩
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (fun i : Fin n => i.val < k) = Finset.Iio j := by
    ext i; simp [j,Fin.lt_def]
  rw [he,Finset.sum_const,nsmul_eq_mul,Fin.card_Iio]

def constV {d : ℕ} (z : Base d → ℂ) : Fin (Size d) → ℂ := fun i => z (bp i)

@[simp] lemma constV_at {d : ℕ} (z : Base d → ℂ) (x : Base d) (s : Fiber d) :
    constV z (atV x s) = z x := by simp [constV,bp,atV]

def project {d : ℕ} (z : Base d → ℂ) (x : Base d) := ∑ y, (proj d (x-y) : ℂ)*z y

lemma rows_zero {d : ℕ} (hd : Odd d) (x : Base d) : ∑ y, (proj d (x-y):ℂ) = 0 := by
  rw [← Complex.ofReal_sum, proj_sum, hd.neg_one_pow]
  norm_num

lemma lap_const {d : ℕ} (hd : Odd d) (z : Base d → ℂ) (x : Base d) (s : Fiber d) :
    (lap d *ᵥ constV z) (atV x s) =
    2^d * (2^d*z x - (∑ y, z y) - project z x) := by
  rw [lap_at]
  calc
    _ = ∑ y, (2:ℂ)^d*((z x-z y)+((proj d (x-y):ℂ)*z x - (proj d (x-y):ℂ)*z y)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases he : x = y
      · simp [he]
      simp only [constV_at, he, false_or]
      rw [rank_sum _ _ (count_bounds (sub_ne_zero.mpr he)).2]
      have eq := congrArg Complex.ofReal (count_eq (sub_ne_zero.mpr he))
      push_cast at eq
      rw [eq]
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,card_base, ← Finset.sum_mul,rows_zero hd,project]
      push_cast
      ring

lemma atV_eq {d : ℕ} (i : Fin (Size d)) : atV (bp i) (fp i) = i := by simp [atV,bp,fp]

lemma fiber_big (d : ℕ) : energy d < Fintype.card (Fiber d) := by
  rw [card_fiber,energy]
  push_cast
  rw [pow_add]
  linarith [show 0 < (2:ℝ)^d by positivity, show 0 < (2:ℝ)^(2*d) by positivity]

lemma no_small {d : ℕ} {z : Fin (Size d) → ℂ}
    (hl : ∀ x s, (lap d *ᵥ z) (atV x s) = (energy d : ℂ) * z (atV x s))
    (hz : ∀ x, ∑ s, z (atV x s) = 0) : z = 0 := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖) Finset.univ_nonempty
  let x := bp i
  let s := fp i
  have hxs : atV x s = i := atV_eq i
  let T := Finset.univ.filter fun j : Base d × Fiber d =>
    j.1 ≠ x ∧ (rank d (s-j.2)).val < count (x-j.1)
  have hform : (lap d *ᵥ z) i =
       ((Fintype.card (Fiber d) : ℂ) + T.card)*z i - ∑ j ∈ T, z (atV j.1 j.2) := by
    have he : (lap d *ᵥ z) i =
        (∑ y : Base d, ∑ u : Fiber d, if y = x then z i - z (atV y u) else 0) +
        ∑ j ∈ T, (z i - z (atV j.1 j.2)) := by
      conv => lhs; rw [← hxs,lap_at]
      unfold T
      rw [Finset.sum_filter,Fintype.sum_prod_type,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hxy : x = y
      · simp [← hxy,hxs]
      · simp [hxy,Ne.symm hxy,hxs]
    rw [he,Finset.sum_sub_distrib (s:=T)]
    have hsum : (∑ y : Base d, ∑ u : Fiber d, if y = x then z i - z (atV y u) else 0) =
        (Fintype.card (Fiber d):ℂ)*z i := by
      rw [Finset.sum_eq_single x]
      · simp [Finset.sum_sub_distrib,hz]
      · intro y _ hy; simp [hy]
      · simp
    rw [hsum,Finset.sum_const,nsmul_eq_mul]
    ring
  have e := hl x s
  rw [hxs,hform,sub_eq_iff_eq_add] at e
  have ee : (((Fintype.card (Fiber d):ℝ) + T.card - energy d : ℝ) : ℂ)*z i =
      ∑ j ∈ T, z (atV j.1 j.2) := by push_cast; linear_combination e
  have hn : (Fintype.card (Fiber d):ℝ) + T.card - energy d > T.card := by linarith [fiber_big d]
  have hb := calc
    ‖(((Fintype.card (Fiber d):ℝ) + T.card - energy d : ℝ) : ℂ)*z i‖
      = ‖∑ j ∈ T, z (atV j.1 j.2)‖ := congrArg _ ee
    _ ≤ ∑ j ∈ T, ‖z (atV j.1 j.2)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ T, ‖z i‖ := Finset.sum_le_sum fun j _ => hi _ (Finset.mem_univ _)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) T.card]),
    Finset.sum_const,nsmul_eq_mul] at hb
  have hnz : ‖z i‖ = 0 := le_antisymm
    (not_lt.mp fun hp => (not_lt.mpr hb) (mul_lt_mul_of_pos_right hn hp)) (norm_nonneg _)
  exact funext fun j => norm_le_zero_iff.mp ((hi j (Finset.mem_univ _)).trans_eq hnz)

lemma fiber_const {d : ℕ} {z : Fin (Size d) → ℂ}
    (hl : lap d *ᵥ z = (energy d : ℂ) • z) :
    ∃ a : Base d → ℂ, z = constV a := by
  have he (t : Fiber d) :
      (fun i => z (atV (bp i) (fp i+t))) - z = 0 := by
    let w := fun i => z (atV (bp i) (fp i+t))
    have hw (x : Base d) (s : Fiber d) : w (atV x s) = z (atV x (s+t)) := by simp [w,bp,fp,atV]
    apply no_small
    · intro x s
      have ha : (lap d *ᵥ w) (atV x s) = (lap d *ᵥ z) (atV x (s+t)) := by
        rw [lap_at,lap_at]
        refine Finset.sum_congr rfl fun y _ => ?_
        apply Fintype.sum_equiv (Equiv.addRight t)
        intro u
        simp only [Equiv.coe_addRight, hw,add_sub_add_right_eq_sub]
      rw [mulVec_sub,Pi.sub_apply,ha,hl,Pi.sub_apply]
      change _ = _ * (w _ - _)
      rw [hw,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_sub]
    intro x
    change ∑ s, (w-z) (atV x s) = 0
    simp only [Pi.sub_apply,hw,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight t) fun s => z (atV x s))
  refine ⟨fun x => z (atV x 0), funext fun i => ?_⟩
  have e := congrFun (sub_eq_zero.mp (he (fp i))) (atV (bp i) 0)
  change z (atV (bp (atV (bp i) 0)) (fp (atV (bp i) 0)+fp i)) = _ at e
  simpa [constV,bp,fp,atV] using e

def projC (d : ℕ) : ComplexMatrix (Size d) := Matrix.of fun i j => (lifted d i j : ℂ)

def vavg {d : ℕ} (z : Fin (Size d) → ℂ) (x : Base d) :=
  (∑ s, z (atV x s))/(size (Fiber d):ℂ)

lemma vavg_const {d : ℕ} (a : Base d → ℂ) : vavg (constV a) = a := by
  funext x
  have h : (Fintype.card (Fiber d):ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [vavg,size,mul_div_cancel_left₀ _ h]

lemma projC_vec {d : ℕ} (z : Fin (Size d) → ℂ) :
    projC d *ᵥ z = constV (project (vavg z)) := by
  funext i
  rw [mulVec,dotProduct,ind_sum]
  simp only [projC,lifted,of_apply,atV,Equiv.symm_apply_apply,Complex.ofReal_div,
    ← Finset.mul_sum, constV,project,bp,vavg]
  apply Finset.sum_congr rfl
  intros
  ring

lemma project_twice {d : ℕ} (a : Base d → ℂ) :
    project (project a) = project a := by
  funext x
  unfold project
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← Finset.sum_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sum, proj_square]

lemma project_total {d : ℕ} (hd : Odd d) (a : Base d → ℂ) : ∑ x, project a x = 0 := by
  unfold project
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum,proj_sum',hd.neg_one_pow]
  simp

lemma projC_sq (d : ℕ) : projC d * projC d = projC d := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,projC_vec,projC_vec,vavg_const,project_twice]

lemma projC_herm (d : ℕ) : (projC d).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply,projC,lifted,of_apply,Complex.star_def,Complex.conj_ofReal]
  rw [proj_symm]

lemma eig_const {d : ℕ} (hd : Odd d) (a : Base d → ℂ) :
    lap d *ᵥ constV a = (energy d : ℂ) • constV a ↔ project a = a := by
  have hn : (2:ℂ)^d ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : (energy d:ℂ) = (2:ℂ)^d * (2^d-1) := by
    unfold energy
    push_cast
    rw [mul_comm 2 d,pow_mul]
    ring
  constructor
  · intro h
    have eh (x : Base d) : a x = (∑ y, a y) + project a x := by
      have e := congrFun h (atV x 0)
      rw [lap_const hd,Pi.smul_apply, smul_eq_mul,constV_at, he,mul_assoc,
        mul_right_inj' hn] at e
      linear_combination e
    have hs : ∑ y, a y = 0 := by
      have e := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => eh x)
      rw [Finset.sum_add_distrib, project_total hd,add_zero,Finset.sum_const,
        Finset.card_univ,card_base,nsmul_eq_mul] at e
      push_cast at e
      have hd' : 0 < d := by obtain ⟨k,hk⟩ := hd; omega
      have h1 : (2:ℂ)^d-1 ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hd'.ne').ne'
      exact (mul_eq_zero.mp (show ((2:ℂ)^d-1)*(∑ y, a y) = 0 by linear_combination -e)).resolve_left h1
    funext x
    simpa only [hs,zero_add] using (eh x).symm
  intro h
  have hs := project_total hd a
  rw [h] at hs
  funext i
  rw [← atV_eq i,lap_const hd,h,hs,Pi.smul_apply,smul_eq_mul,constV_at,he]
  ring

lemma eig_iff {d : ℕ} (hd : Odd d) (z : Fin (Size d) → ℂ) :
    lap d *ᵥ z = (energy d : ℂ) • z ↔ projC d *ᵥ z = z := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := fiber_const h
    rw [projC_vec,vavg_const,(eig_const hd a).mp h]
  intro h
  rw [projC_vec] at h
  rw [← h,eig_const hd,project_twice]
lemma conductance_apply {n : ℕ} (H : OMA.S_arxiv_2611_27863.ComplexMatrix n) (ε : ℝ)
    (i j : Fin n) :
    OMA.S_arxiv_2611_27863.conductance H ε i j =
      ‖(H + (((1 + ε) / Real.sqrt 2 : ℝ) : ℂ) • Complex.I •
        (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n))⁻¹ i j‖ ^ 2 :=
  rfl

lemma conductance_nonneg {n : ℕ} (H : OMA.S_arxiv_2611_27863.ComplexMatrix n) (ε : ℝ)
    (i j : Fin n) :
    0 ≤ OMA.S_arxiv_2611_27863.conductance H ε i j := by
  rw [conductance_apply]
  exact sq_nonneg _

lemma pinning_apply {n : ℕ} (W : OMA.S_arxiv_2611_27863.RealMatrix n) (ε : ℝ) (i : Fin n) :
    OMA.S_arxiv_2611_27863.pinning W ε i = ε * ∑ j : Fin n, W i j :=
  rfl
theorem energyMatrix_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) (E disorder : ℝ) :
    (OMA.S_arxiv_2611_27863.energyMatrix G E disorder).IsSymm := by
  classical
  unfold OMA.S_arxiv_2611_27863.energyMatrix
  ext i j
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply]
  have hlap : (G.lapMatrix ℂ) j i = (G.lapMatrix ℂ) i j :=
    congr_fun (congr_fun (G.isSymm_lapMatrix (R := ℂ)) i) j
  rw [hlap]
  by_cases hij : i = j <;> simp [hij, eq_comm]

theorem energyMatrix_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) (E disorder : ℝ) :
    (OMA.S_arxiv_2611_27863.energyMatrix G E disorder).IsHermitian := by
  classical
  ext i j
  change star (((disorder : ℂ)⁻¹) * ((G.lapMatrix ℂ) j i - (E : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) j i)) =
    ((disorder : ℂ)⁻¹) * ((G.lapMatrix ℂ) i j - (E : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j)
  have hlap : star ((G.lapMatrix ℂ) j i) = (G.lapMatrix ℂ) i j :=
    congr_fun (congr_fun (G.isHermitian_lapMatrix (R := ℂ)) i) j
  rw [star_mul', star_sub, star_mul', hlap]
  by_cases hij : i = j <;> simp [hij, eq_comm, Matrix.one_apply]

lemma im_star_dotProduct_shifted_resolvent {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hHerm : H.IsHermitian) (v : Fin n → ℝ) (δ : ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ (H + Matrix.diagonal (fun i => (v i : ℂ)) +
      ((δ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec z).im =
      δ * ∑ i : Fin n, ‖z i‖ ^ 2 := by
  have hdiagH : (Matrix.diagonal (fun i : Fin n => (v i : ℂ))).IsHermitian := by
    ext i j
    by_cases h : i = j <;> simp [h, eq_comm]
  have hB : (H + Matrix.diagonal (fun i => (v i : ℂ))).IsHermitian := hHerm.add hdiagH
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_im]
  have himB : (star z ⬝ᵥ (H + Matrix.diagonal (fun i => (v i : ℂ))).mulVec z).im = 0 :=
    hB.im_star_dotProduct_mulVec_self z
  rw [himB, zero_add, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hnorm : star z ⬝ᵥ z = ∑ i : Fin n, ((‖z i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm, ← Complex.ofReal_sum, Complex.mul_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
  ring

theorem isUnit_shifted_resolvent {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hHerm : H.IsHermitian) (v : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsUnit (H + Matrix.diagonal (fun i => (v i : ℂ)) +
      ((δ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  set A := H + Matrix.diagonal (fun i => (v i : ℂ)) +
    ((δ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : A.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have him0 : (star (x - y) ⬝ᵥ A.mulVec (x - y)).im = 0 := by
    rw [hsub, dotProduct_zero, Complex.zero_im]
  rw [im_star_dotProduct_shifted_resolvent hHerm v δ (x - y)] at him0
  have hsum0 : ∑ i : Fin n, ‖(x - y) i‖ ^ 2 = 0 := by nlinarith
  have hall0 : ∀ i ∈ Finset.univ, ‖(x - y) i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0
  ext i
  have hnorm0 : ‖(x - y) i‖ = 0 := sq_eq_zero_iff.mp (hall0 i (Finset.mem_univ i))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

lemma isSymm_nonsing_inv {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hSymm : A.IsSymm) :
    A⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hSymm.eq]

theorem ward_identity_im {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hSymm : H.IsSymm) (hHerm : H.IsHermitian) (v : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) (o : Fin n) :
    let A := H + Matrix.diagonal (fun i => (v i : ℂ)) +
      ((δ : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ);
    -(A⁻¹ o o).im = δ * ∑ j : Fin n, ‖A⁻¹ o j‖ ^ 2 := by
  intro A
  have hUnit : IsUnit A := isUnit_shifted_resolvent hHerm v hδ
  have hDet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hUnit
  have hASymm : A.IsSymm := by
    dsimp [A]
    exact (hSymm.add (Matrix.isSymm_diagonal _)).add (Matrix.isSymm_one.smul _)
  have hInvSymm : A⁻¹.IsSymm := isSymm_nonsing_inv hASymm
  set z : Fin n → ℂ := A⁻¹.mulVec (Pi.single o 1)
  have hAz : A.mulVec z = Pi.single o 1 := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
  have hz_apply : ∀ j : Fin n, z j = A⁻¹ o j := by
    intro j
    dsimp [z]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_boole, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact congr_fun (congr_fun hInvSymm o) j
  have him1 : (star z ⬝ᵥ A.mulVec z).im = -(A⁻¹ o o).im := by
    rw [hAz, dotProduct_single, mul_one, Pi.star_apply, hz_apply o, RCLike.star_def,
      Complex.conj_im]
  have him2 : (star z ⬝ᵥ A.mulVec z).im = δ * ∑ j : Fin n, ‖A⁻¹ o j‖ ^ 2 := by
    rw [im_star_dotProduct_shifted_resolvent hHerm v δ z]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz_apply j]
  exact him1.symm.trans him2

theorem conductance_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) (E disorder ε : ℝ) :
    (OMA.S_arxiv_2611_27863.conductance (OMA.S_arxiv_2611_27863.energyMatrix G E disorder) ε).IsSymm := by
  set H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder
  set A := H + (((1 + ε) / Real.sqrt 2 : ℝ) : ℂ) • Complex.I • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n)
  have hASymm : A.IsSymm :=
    (energyMatrix_isSymm G E disorder).add ((Matrix.isSymm_one.smul _).smul _)
  have hInvSymm : A⁻¹.IsSymm := isSymm_nonsing_inv hASymm
  ext i j
  rw [Matrix.transpose_apply, conductance_apply, conductance_apply]
  have hij : A⁻¹ j i = A⁻¹ i j := congr_fun (congr_fun hInvSymm i) j
  rw [hij]
lemma lapMatrix_submatrix_iso {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (e : G ≃g G) :
    (G.lapMatrix ℂ).submatrix e e = G.lapMatrix ℂ := by
  ext i j
  simp only [Matrix.submatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
    e.injective.eq_iff, e.map_rel_iff]
  have hdeg : (G.degree (e i) : ℂ) = (G.degree i : ℂ) := by
    rw [SimpleGraph.degree_eq_sum_if_adj, SimpleGraph.degree_eq_sum_if_adj]
    rw [← Equiv.sum_comp e.toEquiv (fun k => if G.Adj (e i) k then (1 : ℂ) else 0)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [RelIso.coe_fn_toEquiv, e.map_rel_iff]
  rw [hdeg]

lemma energyMatrix_submatrix_iso {n : ℕ} {G : SimpleGraph (Fin n)} (E disorder : ℝ)
    (e : G ≃g G) :
    (OMA.S_arxiv_2611_27863.energyMatrix G E disorder).submatrix e e =
      OMA.S_arxiv_2611_27863.energyMatrix G E disorder := by
  classical
  unfold OMA.S_arxiv_2611_27863.energyMatrix
  ext i j
  have hlap := congr_fun (congr_fun (lapMatrix_submatrix_iso e) i) j
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, e.injective.eq_iff] at hlap ⊢
  rw [hlap]

theorem conductance_apply_iso {n : ℕ} {G : SimpleGraph (Fin n)} (E disorder ε : ℝ)
    (e : G ≃g G) (i j : Fin n) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    OMA.S_arxiv_2611_27863.conductance H ε (e i) (e j) =
      OMA.S_arxiv_2611_27863.conductance H ε i j := by
  intro H
  rw [conductance_apply, conductance_apply]
  set A := H + (((1 + ε) / Real.sqrt 2 : ℝ) : ℂ) • Complex.I • (1 : OMA.S_arxiv_2611_27863.ComplexMatrix n)
  have hAsub : A.submatrix e.toEquiv e.toEquiv = A := by
    ext a b
    have hH := congr_fun (congr_fun (energyMatrix_submatrix_iso E disorder e) a) b
    simp only [A, H, Matrix.submatrix_apply, RelIso.coe_fn_toEquiv, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, e.injective.eq_iff] at hH ⊢
    rw [hH]
  have hInv : A⁻¹.submatrix e.toEquiv e.toEquiv = A⁻¹ := by
    rw [← Matrix.inv_submatrix_equiv A e.toEquiv e.toEquiv, hAsub]
  have hij : A⁻¹ (e i) (e j) = A⁻¹ i j := congr_fun (congr_fun hInv i) j
  rw [hij]

theorem pinning_apply_iso {n : ℕ} {G : SimpleGraph (Fin n)} (E disorder ε : ℝ)
    (e : G ≃g G) (i : Fin n) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    let W := OMA.S_arxiv_2611_27863.conductance H ε;
    OMA.S_arxiv_2611_27863.pinning W ε (e i) = OMA.S_arxiv_2611_27863.pinning W ε i := by
  intro H W
  rw [pinning_apply, pinning_apply]
  congr 1
  rw [← Equiv.sum_comp e.toEquiv (fun j => W (e i) j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact conductance_apply_iso E disorder ε e i j

theorem pinning_const {n : ℕ} {G : SimpleGraph (Fin n)}
    (htrans : ∀ i j : Fin n, ∃ e : G ≃g G, e i = j)
    (E disorder ε : ℝ) (i j : Fin n) :
    let H := OMA.S_arxiv_2611_27863.energyMatrix G E disorder;
    let W := OMA.S_arxiv_2611_27863.conductance H ε;
    OMA.S_arxiv_2611_27863.pinning W ε i = OMA.S_arxiv_2611_27863.pinning W ε j := by
  intro H W
  obtain ⟨e, rfl⟩ := htrans i j
  exact (pinning_apply_iso E disorder ε e i).symm

open scoped Matrix

namespace Spectral
variable {n : ℕ}

structure Cut (L P : ComplexMatrix n) : Prop where
  sq : P * P = P
  herm : P.IsHermitian
  lp : L * P = 0
  pl : P * L = 0
  ker : ∀ x, L *ᵥ x = 0 → P *ᵥ x = x

def core (d : ℕ) : ComplexMatrix (Size d) := lap d - (energy d : ℂ) • (1 : ComplexMatrix (Size d))

lemma core_cut {d : ℕ} (hd : Odd d) : Cut (core d) (projC d) := by
  have h (x : Fin (Size d) → ℂ) : core d *ᵥ x = 0 ↔ projC d *ᵥ x = x := by
    rw [core,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero,eig_iff hd]
  have hl : core d * projC d = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,zero_mulVec,h,mulVec_mulVec,projC_sq]
  refine ⟨projC_sq _,projC_herm _,hl,?_,fun x => (h x).mp⟩
  have he : core d = energyMatrix (graph d) (energy d) 1 := by
    simp only [energyMatrix,Complex.ofReal_one,inv_one,one_smul]; rfl
  have hL : (core d).IsHermitian := he.symm ▸ energyMatrix_isHermitian _ _ _
  have he' := congrArg conjTranspose hl
  rwa [conjTranspose_mul,hL.eq,(projC_herm d).eq,conjTranspose_zero] at he'

def diagV (v : Sites n) := Matrix.diagonal (fun i => (v i : ℂ))

def sh (v : Sites n) (δ : ℝ) := diagV v + ((δ:ℂ)*Complex.I) • (1 : ComplexMatrix n)

def reg (P : ComplexMatrix n) (t : ℝ) := P + (t:ℂ) • (1 - P)

def limitG (L P D : ComplexMatrix n) := P * (L + D * P)⁻¹

lemma im_sh (v : Sites n) (δ : ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ sh v δ *ᵥ z).im = δ * ∑ i, ‖z i‖ ^ 2 := by
  simpa only [zero_add,sh,diagV] using im_star_dotProduct_shifted_resolvent
    (H:=0) (by simp) v δ z

lemma dot_proj {P : ComplexMatrix n} (h : P.IsHermitian) {x : Fin n → ℂ}
    (hx : P *ᵥ x = x) (y : Fin n → ℂ) :
    star x ⬝ᵥ P *ᵥ y = star x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← h.eq, ← star_mulVec,hx]

variable {L P : ComplexMatrix n} {δ : ℝ}

lemma Cut.det (h : Cut L P) (v : Sites n) (hδ : 0 < δ) :
    IsUnit (L + sh v δ * P).det := by
  rw [← isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y e
  let z := x-y
  let u := P *ᵥ z
  have hu : P *ᵥ u = u := by unfold u; rw [mulVec_mulVec,h.sq]
  have ez : L *ᵥ z + sh v δ *ᵥ u = 0 := by
    simpa only [z,u,← mulVec_mulVec,add_mulVec] using
      (show (L + sh v δ * P) *ᵥ z = 0 by rw [show z = x-y from rfl,mulVec_sub,e,sub_self])
  have es := congrArg (fun w => P *ᵥ w) ez
  change P *ᵥ (_ + _) = P *ᵥ 0 at es
  rw [mulVec_add,mulVec_mulVec,h.pl,zero_mulVec,zero_add,mulVec_zero] at es
  have im := im_sh v δ u
  rw [← dot_proj h.herm hu, es, dotProduct_zero,Complex.zero_im] at im
  have hs := (mul_eq_zero.mp im.symm).resolve_left hδ.ne'
  have hz : u = 0 := by
    funext i
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖u i‖)).mp hs i (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)
  rw [hz,mulVec_zero,add_zero] at ez
  exact sub_eq_zero.mp ((h.ker z ez).symm.trans hz)

lemma Cut.lim (h : Cut L P) (v : Sites n) (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => ((t:ℂ)⁻¹ • L + sh v δ)⁻¹) (𝓝[>] 0)
      (𝓝 (limitG L P (sh v δ))) := by
  let B := fun t => L + sh v δ * reg P t
  have hr : Tendsto (reg P) (𝓝[>] 0) (𝓝 P) := by
    have h' : Continuous (reg P) := by unfold reg; fun_prop
    simpa [reg] using (h'.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hb : Tendsto B (𝓝[>] 0) (𝓝 (L + sh v δ * P)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hr)
  have hd := continuous_id.matrix_det.tendsto _ |>.comp hb
  have ha := continuous_id.matrix_adjugate.tendsto _ |>.comp hb
  have hi : Tendsto (fun t => (B t)⁻¹) (𝓝[>] 0) (𝓝 (L + sh v δ * P)⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (hd.inv₀ (h.det v hδ).ne_zero).smul ha
  apply (hr.mul hi).congr'
  filter_upwards [hd.eventually (eventually_ne_nhds (h.det v hδ).ne_zero),
    self_mem_nhdsWithin] with t ht ht'
  change (B t).det ≠ 0 at ht
  have hne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht')
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc,Matrix.add_mul,Matrix.smul_mul]
  have he : L * reg P t = (t:ℂ) • L := by
    rw [reg,Matrix.mul_add,h.lp,Matrix.mul_smul,Matrix.mul_sub,Matrix.mul_one,h.lp,sub_zero,zero_add]
  rw [he,inv_smul_smul₀ hne]
  exact Matrix.mul_nonsing_inv (B t) (isUnit_iff_ne_zero.mpr ht)

lemma Cut.eqn (h : Cut L P) (v : Sites n) (hδ : 0 < δ) :
    P * sh v δ * limitG L P (sh v δ) = P := by
  have e : P * (L + sh v δ * P) = P * sh v δ * P := by
    rw [Matrix.mul_add,h.pl,zero_add,Matrix.mul_assoc]
  rw [limitG,← Matrix.mul_assoc,← e,Matrix.mul_assoc,mul_nonsing_inv _ (h.det v hδ),Matrix.mul_one]

lemma fixed (h : Cut L P) (D : ComplexMatrix n) :
    P * limitG L P D = limitG L P D := by rw [limitG,← Matrix.mul_assoc,h.sq]

lemma Cut.free (h : Cut L P) (hδ : 0 < δ) :
    limitG L P (sh 0 δ) = ((δ:ℂ)*Complex.I)⁻¹ • P := by
  have he := h.eqn 0 hδ
  have hz : sh (0 : Sites n) δ = ((δ:ℂ)*Complex.I) • (1 : ComplexMatrix n) := by
    simp [sh,diagV]
  rw [hz,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,fixed h] at he
  rw [hz]
  conv => rhs; rw [← he,inv_smul_smul₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hδ.ne') Complex.I_ne_zero)]

end Spectral
open Spectral

def gain (d : ℕ) := 2 / (1+pin d)^2

def conduct (d : ℕ) (t : ℝ) :=
  conductance (energyMatrix (graph d) (energy d) t) (pin d)

def eta (d : ℕ) (t : ℝ) := pinning (conduct d t) (pin d) (origin d)
def eta0 (d : ℕ) := pin d * (gain d * proj d 0 / size (Fiber d))

lemma pin_pos (d : ℕ) : 0 < pin d := by unfold pin; positivity

lemma gain_pos (d : ℕ) : 0 < gain d := by have := pin_pos d; unfold gain; positivity

lemma tendsto_matrix {R X : Type} [TopologicalSpace R] {n : ℕ} {l : Filter X}
    {f : X → Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin n) R} :
    Tendsto f l (𝓝 B) ↔ ∀ i j, Tendsto (fun x => f x i j) l (𝓝 (B i j)) := by
  constructor
  · exact fun h i j => ((continuous_id.matrix_elem i j).tendsto B).comp h
  intro h
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j

lemma conduct_lim {d : ℕ} (hd : Odd d) :
    Tendsto (conduct d) (𝓝[>] 0) (𝓝 (rawW d (gain d))) := by
  let δ := (1+pin d)/√2
  have hδ : 0 < δ := by have := pin_pos d; unfold δ; positivity
  have h := (core_cut hd).lim 0 hδ
  rw [(core_cut hd).free hδ] at h
  have hz : sh (0 : Sites (Size d)) δ = (δ:ℂ) • Complex.I • (1 : ComplexMatrix (Size d)) := by
    simp [sh,diagV,smul_smul]
  rw [hz] at h
  apply tendsto_matrix.mpr
  intro i j
  have h' := ((tendsto_matrix.mp h i j).norm.pow 2)
  have he : ‖(((δ:ℂ)*Complex.I)⁻¹ • projC d) i j‖^2 = rawW d (gain d) i j := by
    rw [Matrix.smul_apply,smul_eq_mul,norm_mul,norm_inv,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_of_nonneg hδ.le,mul_pow,inv_pow]
    simp only [projC,Matrix.of_apply,Complex.norm_real,Real.norm_eq_abs,sq_abs,rawW,
      gain,δ,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),inv_div]
  rw [he] at h'
  exact h'

lemma raw_sum (d : ℕ) (q : ℝ) (i : Fin (Size d)) :
    ∑ j, rawW d q i j = q * proj d 0 / size (Fiber d) := by
  have hm : 0 < size (Fiber d) := by unfold size; positivity
  rw [ind_sum]
  simp only [rawW,lifted,Matrix.of_apply,atV,Equiv.symm_apply_apply,div_pow,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_div,proj_rowsq]
  change size (Fiber d) * _ = _
  field_simp

lemma eta_lim {d : ℕ} (hd : Odd d) : Tendsto (eta d) (𝓝[>] 0) (𝓝 (eta0 d)) := by
  rw [eta0,← raw_sum d (gain d) (origin d)]
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => tendsto_matrix.mp (conduct_lim hd) _ j)

lemma eta_pos (d : ℕ) : 0 < eta0 d := by
  have hh : 0 < proj d 0 := by linarith [(proj_diag_bounds d).1]
  have := pin_pos d
  have := gain_pos d
  unfold eta0 size
  positivity

lemma gain_bounds {d : ℕ} (hd : 10 ≤ d) :
    1.995 ≤ gain d ∧ gain d ≤ 2 := by
  have hp := pin_pos d
  have hu : pin d ≤ 1/1024 := by
    unfold pin
    apply one_div_le_one_div_of_le (by norm_num)
    exact le_trans (by norm_num : (1024:ℝ) ≤ 2^10)
      (pow_le_pow_right₀ (by norm_num) hd)
  rw [gain,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

lemma size_V (d : ℕ) : size (Fin (Size d)) = 2^d * size (Fiber d) := by
  rw [size,Fintype.card_fin]
  exact size_prod d _

lemma scale_eta (d : ℕ) :
    scale d * √(eta0 d) = √(gain d * proj d 0) := by
  have hp := pin_pos d
  have hm : 0 < size (Fiber d) := by unfold size; positivity
  rw [scale,← Real.sqrt_mul (by positivity),eta0,
    show (2:ℝ)^(2*d+2) = size (Fiber d) by simp [size,card_fiber]]
  congr 1
  field_simp

lemma pin_bound {d : ℕ} (hd : 10 ≤ d) {r : ℝ} (hr : 0 < r) (hu : r < 1) :
    r*eta0 d * size (Fin (Size d)) ≤ 2 := by
  have hm : 0 < size (Fiber d) := by unfold size; positivity
  have he : r*eta0 d * size (Fin (Size d)) = r * gain d * proj d 0 := by
    rw [eta0,pin,size_V]; field_simp
  rw [he]
  have hg := gain_pos d
  obtain ⟨h1,h2⟩ := proj_diag_bounds d
  have hh : 0 ≤ proj d 0 := by linarith
  exact (mul_le_mul hu.le (gain_bounds hd).2 hg.le zero_le_one |>.trans_eq (one_mul _)) |>.trans'
    (mul_le_of_le_one_right (mul_pos hr hg).le h2)

lemma W_symm (d : ℕ) (q : ℝ) : (rawW d q).IsSymm := by
  ext i j
  simp only [transpose_apply,rawW,lifted,of_apply]
  rw [proj_symm]

lemma W_nn (d : ℕ) {q : ℝ} (hq : 0 ≤ q) (i j : Fin (Size d)) :
    0 ≤ rawW d q i j := mul_nonneg hq (sq_nonneg _)

lemma W_scale (d : ℕ) (q r : ℝ) : r • rawW d q = rawW d (r*q) := by
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,rawW,of_apply,mul_assoc]

def Zratio {n : ℕ} (W : RealMatrix n) (b : ℝ) (o : Fin n) :=
  volumeZ W W b o / volumeZ W 0 b o

lemma S_lim {d : ℕ} (hd : Odd d) {r : ℝ} (hr : 0 < r)
    (hD : 0 < volumeZ (rawW d (r*gain d)) 0 (r*eta0 d) (origin d)) :
    Tendsto (S d r) (𝓝[>] 0)
      (𝓝 (√(gain d * proj d 0)* Zratio (rawW d (r*gain d)) (r*eta0 d) (origin d))) := by
  let U := fun t => r • conduct d t
  let W := rawW d (r*gain d)
  let o := origin d
  have hU : Tendsto U (𝓝[>] 0) (𝓝 W) := by
    unfold W
    rw [← W_scale]
    exact tendsto_const_nhds.smul (conduct_lim hd)
  have hnn (t : ℝ) (i j) : 0 ≤ U t i j := mul_nonneg hr.le (conductance_nonneg _ _ _ _)
  have hsy (t : ℝ) : (U t).IsSymm := (conductance_isSymm _ _ _ _).smul _
  have hb := (eta_lim hd).const_mul r
  have hp := mul_pos hr (eta_pos d)
  have h1 := volumeZ_lim o hU hU hb (W_symm _ _) hp
    (Eventually.of_forall fun t => ⟨hsy t, hnn t, hnn t⟩)
  have h2 := volumeZ_lim o hU (tendsto_const_nhds (x:=(0 : RealMatrix (Size d)))) hb
    (W_symm _ _) hp (Eventually.of_forall fun t => ⟨hsy t, hnn t, by simp⟩)
  rw [← scale_eta]
  apply (((eta_lim hd).sqrt.const_mul (scale d)).mul (h1.div h2 hD.ne')).congr'
  filter_upwards [(eta_lim hd).eventually (lt_mem_nhds (eta_pos d))] with t ht
  have he : pinning (conduct d t) (pin d) = fun _ => eta d t :=
    funext fun i => pinning_const (transitive d) (energy d) t (pin d) i (origin d)
  change scale d * √(eta d t) * (volumeZ (U t) (U t) (r*eta d t) o / volumeZ (U t) 0 (r*eta d t) o) =
    scale d * sigmaMoment (conduct d t) (pinning (conduct d t) (pin d)) r (1/2) o
  rw [he,rescale (conduct d t) o hr ht (conductance_nonneg _ _)]
  unfold U
  ring

theorem lower_rate (r : ℝ) (hr : 0 < r) (hu : r < 1)
    (he : onePointIntegral (1/2) r = onePointTarget (1/2)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop, Odd d → ∀ᶠ t : ℝ in 𝓝[>] 0,
      c * (1.242:ℝ)^d ≤ S d r t := by
  have hl := Bounds.lower_r hr he
  have hcs := cSigma_pos
  refine ⟨(1/4)*cSigma*0.00001*(0.01/1.242)^10,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 10] with d hd
  intro ho
  obtain ⟨h1,h2⟩ := gain_bounds hd
  have hg := gain_pos d
  have hq : 0.219 ≤ r*gain d := by nlinarith
  have hq' : r*gain d ≤ 2 := by nlinarith
  obtain ⟨hD,hN⟩ := ratio (W_nn d (mul_pos hr hg).le) (mul_pos hr (eta_pos d))
    (pin_bound hd hr hu) (rate_pos d 0) (raw_bound hq hq' hd)
  have hs : 1/4 < √(gain d*proj d 0) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [(proj_diag_bounds d).1]
  have h' := lt_of_lt_of_le (mul_lt_mul_of_pos_right hs (mul_pos hcs (rate_pos d 0)))
    (mul_le_mul_of_nonneg_left hN (sqrt_nonneg _))
  have h'' := (S_lim ho hr hD).eventually (lt_mem_nhds h')
  filter_upwards [h''] with t ht
  change 1/4 * (cSigma * rate d 0) < S d r t at ht
  refine le_trans (le_of_eq ?_) ht.le
  simp only [rate,Nat.sub_zero]
  ring

namespace Anderson
open ProbabilityTheory

def den (x : ℝ) := ENNReal.ofReal (x/π)
def std (x : ℝ) := den (D 1 x)
def flat (_ : ℝ) := den 1
def mid (x : ℝ) := den (√(D 1 x))
def tr (x : ℝ) := den (trial x)

lemma den_mul (x a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal a * den x = den (a*x) := by
  rw [den,den, ← ENNReal.ofReal_mul ha,mul_div_assoc]

lemma den_mono {x y : ℝ} (h : x ≤ y) : den x ≤ den y :=
  ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right h pi_pos.le)

lemma den_meas : Measurable den := by unfold den; fun_prop
lemma std_meas : Measurable std := by unfold std den D; fun_prop
lemma flat_meas : Measurable flat := measurable_const
lemma mid_meas : Measurable mid := by unfold mid den D; fun_prop
lemma tr_meas : Measurable tr := by unfold tr den trial D; fun_prop

lemma trial_bounds (x : ℝ) : √(D 1 x) ≤ 72*trial x ∧ trial x ≤ 27*√(D 1 x) := by
  have hD := D_pos one_pos x
  have hs : D 1 x ≤ √(D 1 x) := by
    apply Real.le_sqrt hD.le hD.le |>.mpr
    have he := D_le one_pos x
    norm_num at he
    nlinarith
  have hl : 0.0135 * D 0.4273 x ≤ 1.235*D 1.312 x := by
    unfold D
    field_simp
    nlinarith [sq_nonneg x]
  have hu (a : ℝ) (ha : 1 ≤ a) : D a x ≤ D 1 x := by
    unfold D
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have ht : √(D 1 x) ≤ 72 * √(D 72 x) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hD.le,mul_pow,Real.sq_sqrt (D_pos (by norm_num : (0:ℝ)<72) x).le]
    unfold D
    field_simp
    nlinarith [sq_nonneg x]
  unfold trial
  constructor
  · linarith only [hl,ht,D_pos (by norm_num : (0:ℝ)<4.097) x,D_pos (by norm_num : (0:ℝ)<18.82) x]
  · linarith only [hs,hD,hu 1.312 (by norm_num),hu 4.097 (by norm_num),hu 18.82 (by norm_num),
      D_pos (by norm_num : (0:ℝ)<0.4273) x,Real.sqrt_le_sqrt (hu 72 (by norm_num))]

lemma tr_pos (x : ℝ) : 0 < trial x := by
  linarith only [(trial_bounds x).1,Real.sqrt_pos_of_pos (D_pos one_pos x)]

lemma tr_int (y : ℝ) : Integrable (fun x => trial x * D 1 (x-y)) := by
  have h1 := (intDD (by norm_num : (0:ℝ)<1.312) y).const_mul (1.235:ℝ)
  have h2 := (intDD (by norm_num : (0:ℝ)<4.097) y).const_mul (3.405:ℝ)
  have h3 := (intDD (by norm_num : (0:ℝ)<18.82) y).const_mul (21.03:ℝ)
  have h4 := (intDD (by norm_num : (0:ℝ)<0.4273) y).const_mul (0.0135:ℝ)
  simp only [trial, add_mul,sub_mul,mul_assoc]
  exact (((h1.fun_add h2).fun_add h3).sub' h4).fun_add (tailD y)

lemma scale_lin {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x = ∫⁻ y, ENNReal.ofReal c * f (c*y) := by
  have hd (x : ℝ) (_ : x ∈ (univ : Set ℝ)) :
      HasDerivWithinAt (fun z => c*z) c univ x := by
    simpa using ((hasDerivAt_id' x).const_mul c).hasDerivWithinAt (s:=univ)
  have hi : InjOn (fun x : ℝ => c*x) univ := fun _ _ _ _ => mul_left_cancel₀ hc.ne'
  have hs : (fun x : ℝ => c*x) '' univ = univ := by
    exact eq_univ_of_forall fun z => ⟨z/c,mem_univ _,mul_div_cancel₀ _ hc.ne'⟩
  have e := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hi f
  rwa [hs,Measure.restrict_univ,abs_of_pos hc] at e

lemma inv_lin (c : ℝ) (hc : |c| = 1) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x = ∫⁻ y, ENNReal.ofReal (1/y^2) * f (c/y) := by
  have hne : c ≠ 0 := abs_pos.mp (by rw [hc]; norm_num)
  have hd (x : ℝ) (hx : x ∈ ({0}ᶜ : Set ℝ)) :
      HasDerivWithinAt (fun z => c/z) (-c/x^2) {0}ᶜ x := by
    simpa using ((hasDerivAt_const x c).fun_div (hasDerivAt_id' x) (show x ≠ 0 from hx)).hasDerivWithinAt
      (s:=({0}ᶜ : Set ℝ))
  have hi : InjOn (fun x : ℝ => c/x) {0}ᶜ := by
    intro x _ y _ h
    exact (div_div_cancel₀ hne).symm.trans ((congrArg (fun z => c/z) h).trans (div_div_cancel₀ hne))
  have hs : (fun x : ℝ => c/x) '' {0}ᶜ = {0}ᶜ := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact div_ne_zero hne hy
    · exact fun hx => ⟨c/x,div_ne_zero hne hx,div_div_cancel₀ hne⟩
  have e := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_singleton _).compl hd hi f
  simpa only [hs,restrict_compl_singleton,abs_div,abs_neg,hc,abs_pow, sq_abs] using e

lemma std_inv (c : ℝ) (hc : |c| = 1) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, std x * f (c/x)) = ∫⁻ y, std y * f y := by
  rw [inv_lin c hc (fun x => std x * f (c/x))]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  have hne : c ≠ 0 := abs_pos.mp (by rw [hc]; norm_num)
  rw [div_div_cancel₀ hne,← mul_assoc,std,den_mul _ _ (by positivity)]
  have h2 : c^2 = 1 := by rw [← sq_abs,hc,one_pow]
  have he : 1/y^2 * D 1 (c/y) = D 1 y := by
    unfold D
    rw [div_pow,h2]
    field_simp
    <;> ring
  rw [he]; rfl

def mix (p q : ℝ → ℝ≥0∞) (y : ℝ) := ENNReal.ofReal 2 * ∫⁻ x, p x * q (2*y-x)

lemma mix_eq {p q f : ℝ → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q) (hf : Measurable f) :
    (∫⁻ x, p x * ∫⁻ y, q y * f ((x+y)/2)) = ∫⁻ z, mix p q z * f z := by
  rw [add_push hp hq (show Measurable (fun w => f (w/2)) by fun_prop),
    scale_lin (by norm_num : (0:ℝ) < 2)]
  apply lintegral_congr
  intro y
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0), mix,mul_assoc]

lemma mix_std {p : ℝ → ℝ} {y : ℝ} (hp : ∀ x, 0 ≤ p x)
    (hi : Integrable (fun x => p x * D 1 (x-2*y))) :
    mix (fun x => den (p x)) std y = den ((2 * ∫ x, p x * D 1 (x-2*y))/π) := by
  have hn (x : ℝ) : 0 ≤ p x * D 1 (x-2*y) := mul_nonneg (hp x) (D_pos one_pos _).le
  have he (x : ℝ) : den (p x) * std (2*y-x) =
      ENNReal.ofReal ((p x*D 1 (x-2*y))/π/π) := by
    rw [std,den,den, ← ENNReal.ofReal_mul (div_nonneg (hp _) pi_pos.le)]
    unfold D
    rw [sub_sq_comm (2*y) x]
    congr 1
    ring
  unfold mix
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal ((hi.div_const π).div_const π)
    (ae_of_all _ fun x => div_nonneg (div_nonneg (hn x) pi_pos.le) pi_pos.le),
    ← ENNReal.ofReal_mul (by norm_num), integral_div, integral_div, den]
  congr 1
  ring

lemma mix_std_std {y : ℝ} (hy : y ≠ 0) : mix std std y = std y := by
  change mix (fun x => den (D 1 x)) std y = den (D 1 y)
  rw [mix_std (p:=D 1) (fun x => (D_pos one_pos x).le) (intDD one_pos _),
    convolution one_pos (by positivity)]
  unfold D
  congr 1
  field_simp
  <;> ring

lemma mix_tr_std {y : ℝ} (hy : y ≠ 0) :
    mix tr std y ≤ ENNReal.ofReal 1.24 * (tr (-1/y) * ENNReal.ofReal (1/|y|)) := by
  rw [show tr = (fun x => den (trial x)) from rfl,
    mix_std (fun x => (tr_pos x).le) (tr_int _), mul_comm (den _),den_mul _ _ (by positivity),
    den_mul _ _ (by norm_num)]
  apply den_mono
  rw [div_le_iff₀ pi_pos]
  exact (trial_step y hy).trans_eq (by ring)

lemma mix_flat_std (y : ℝ) : mix flat std y = ENNReal.ofReal 2 * flat y := by
  have hi : Integrable (fun x => (1:ℝ) * D 1 (x-2*y)) := by simpa using intD one_pos (2*y)
  rw [show flat = (fun _ => den 1) from rfl, mix_std (p:=fun _ => 1) (fun _ => zero_le_one) hi,
    den_mul _ _ (by norm_num)]
  simp only [one_mul,int_D one_pos,div_one,mul_one,mul_div_cancel_right₀ _ pi_pos.ne']

lemma mix_swap (p q : ℝ → ℝ≥0∞) (y : ℝ) : mix p q y = mix q p y := by
  unfold mix
  rw [← lintegral_sub_left_eq_self (μ:=volume) (fun x => p x * q (2*y-x)) (2*y)]
  simp only [sub_sub_cancel,mul_comm (p _)]

lemma mix_mid (y : ℝ) : mix mid mid y ≤ ENNReal.ofReal 2 * flat y := by
  have hi : ∫⁻ x, mid x * mid (2*y-x) ≤
      ∫⁻ x, ENNReal.ofReal (1/2) * (std x * flat (2*y-x) + flat x * std (2*y-x)) := by
    apply lintegral_mono
    intro x
    have hp := D_pos one_pos x
    have hq := D_pos one_pos (2*y-x)
    dsimp only [mid,std,flat,den]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    nlinarith [sq_nonneg (√(D 1 x) - √(D 1 (2*y-x))),Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (by unfold std den D flat; fun_prop)] at hi
  refine (mul_le_mul_right hi (ENNReal.ofReal 2)).trans ?_
  rw [mul_left_comm,mul_add,← mix,← mix,mix_swap std,mix_flat_std,← two_mul,← mul_assoc]
  have he : ENNReal.ofReal (1/2)*2 = 1 := by
    have h := ENNReal.ofReal_mul (q:=2) (by norm_num : (0:ℝ) ≤ 1/2)
    norm_num at h
    exact h.symm
  rw [he,one_mul]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X W U : Ω → ℝ}
  {p q : ℝ → ℝ≥0∞} {a b : ℝ≥0∞}

def HasLaw (μ : Measure Ω) (X : Ω → ℝ) :=
  ∀ f : ℝ → ℝ≥0∞, Measurable f → ∫⁻ ω, f (X ω) ∂μ = ∫⁻ y, std y * f y

def Dom (μ : Measure Ω) (X W : Ω → ℝ) (a : ℝ≥0∞) (p : ℝ → ℝ≥0∞) :=
  ∀ f : ℝ → ℝ≥0∞, Measurable f →
    (∫⁻ ω, ENNReal.ofReal (W ω)*f (X ω) ∂μ) ≤ a * ∫⁻ y, p y * f y

lemma HasLaw.ne (h : HasLaw μ X) (hx : Measurable X) : ∀ᵐ ω ∂μ, X ω ≠ 0 := by
  let f := ({0} : Set ℝ).indicator (fun _ => (1:ℝ≥0∞))
  have e := h f (measurable_const.indicator (measurableSet_singleton _))
  have h0 : (∫⁻ y, std y * f y) = 0 := by
    rw [← lintegral_zero (μ:=(volume : Measure ℝ))]
    apply lintegral_congr_ae
    filter_upwards [volume.ae_ne (0:ℝ)] with y hy
    simp [f,hy]
  have hm : Measurable f := measurable_const.indicator (measurableSet_singleton _)
  rw [h0,lintegral_eq_zero_iff (show Measurable (fun ω => f (X ω)) by fun_prop)] at e
  filter_upwards [e] with ω hω
  intro hω'
  simp [f,hω'] at hω

lemma HasLaw.inv (h : HasLaw μ X) (c : ℝ) (hc : |c| = 1) : HasLaw μ (fun ω => c/X ω) := by
  intro f hf
  rw [h (fun x => f (c/x)) (by fun_prop), std_inv c hc]

lemma HasLaw.dom (h : HasLaw μ X) : Dom μ X (fun _ => 1) 1 std := by
  intro f hf
  simp only [ENNReal.ofReal_one,one_mul,h f hf,le_refl]

lemma HasLaw.weight (h : HasLaw μ X) {g : ℝ → ℝ} (hg : Measurable g) (hp : Measurable p)
    (e : ∀ y, std y * ENNReal.ofReal (g y) ≤ a * p y) : Dom μ X (g ∘ X) a p := by
  intro f hf
  simp only [Function.comp_apply]
  rw [h (fun y => ENNReal.ofReal (g y) * f y) (by fun_prop)]
  have hu (y : ℝ) : std y * (ENNReal.ofReal (g y)*f y) ≤ a*(p y * f y) := by
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_left (e y) _
  rw [← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_mono hu

lemma Dom.up (h : Dom μ X W a p) (ha : a ≤ b) : Dom μ X W b p := by
  intro f hf
  exact (h f hf).trans (mul_le_mul_left ha _)

lemma Dom.le (h : Dom μ X W a p) (he : ∀ ω, U ω ≤ W ω) : Dom μ X U a p := by
  intro f hf
  exact le_trans (lintegral_mono fun ω => mul_le_mul_left (ENNReal.ofReal_le_ofReal (he ω)) _) (h f hf)

lemma Dom.change (h : Dom μ X W a p) (hq : Measurable q)
    (he : ∀ᵐ y : ℝ, p y ≤ b * q y) : Dom μ X W (a*b) q := by
  intro f hf
  refine (h f hf).trans ?_
  rw [mul_assoc,← lintegral_const_mul b (show Measurable (fun y => q y * f y) by fun_prop)]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [he] with y hy
  try dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_left hy _

lemma Dom.recip (h : Dom μ X W a p) (hq : Measurable q) {g : ℝ → ℝ}
    (hg : Measurable g) (hnn : ∀ x, 0 ≤ g x) (he : ∀ y : ℝ, y ≠ 0 →
        p y * ENNReal.ofReal (g y) ≤ b * (ENNReal.ofReal (1/y^2)*q (-1/y))) :
    Dom μ (fun ω => -1/X ω) (fun ω => W ω * g (X ω)) (a*b) q := by
  intro f hf
  have hn := h (fun x => ENNReal.ofReal (g x) * f (-1/x)) (by fun_prop)
  refine le_trans (lintegral_mono fun ω => ?_) (hn.trans ?_)
  · dsimp only
    rw [← mul_assoc]
    rw [ENNReal.ofReal_mul' (hnn _)]
  rw [mul_assoc,← lintegral_const_mul b (show Measurable (fun y => q y * f y) by fun_prop),
    inv_lin (-1) (by norm_num) (fun y => b * (q y * f y))]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  try dsimp only
  rw [← mul_assoc]
  exact (mul_le_mul_left (he y hy) _).trans (le_of_eq (by ac_rfl))

def avgX (X : Ω → ℝ) (z : Ω × Ω) := (X z.1 + X z.2)/2

variable [SFinite μ]

lemma HasLaw.avg (h : HasLaw μ X) (hx : Measurable X) : HasLaw (μ.prod μ) (avgX X) := by
  intro f hf
  have hm : Measurable (avgX X) := by unfold avgX; fun_prop
  rw [lintegral_prod _ (by fun_prop)]
  have e (w : Ω) := h (fun y => f ((X w+y)/2)) (by fun_prop)
  unfold avgX
  simp_rw [e]
  rw [h (fun x => ∫⁻ y, std y * f ((x+y)/2)) (by have := std_meas; fun_prop), mix_eq std_meas std_meas hf]
  apply lintegral_congr_ae
  filter_upwards [volume.ae_ne (0:ℝ)] with y hy
  rw [mix_std_std hy]

lemma Dom.pair (h : Dom μ X W a p) (h' : Dom μ X U b q)
    (hx : Measurable X) (hw : Measurable W) (hu : Measurable U)
    (hp : Measurable p) (hq : Measurable q) (hn : ∀ ω, 0 ≤ W ω) :
    Dom (μ.prod μ) (avgX X) (fun z => W z.1*U z.2) (a*b) (mix p q) := by
  intro f hf
  let g := fun x => ∫⁻ y, q y * f ((x+y)/2)
  have hg : Measurable g := by unfold g; fun_prop
  have hm : Measurable (fun z : Ω × Ω => ENNReal.ofReal (W z.1 * U z.2)*f (avgX X z)) := by
    unfold avgX
    fun_prop
  rw [lintegral_prod _ hm.aemeasurable, ← mix_eq hp hq hf, mul_assoc,
    ← lintegral_const_mul _ (by fun_prop)]
  simp only [mul_left_comm b (p _)]
  refine le_trans (lintegral_mono fun ω => ?_) (h (fun x => b*g x) (by fun_prop))
  try dsimp only
  have e := h' (fun y => f ((X ω+y)/2)) (by fun_prop)
  refine le_trans ?_ (mul_le_mul_right e (ENNReal.ofReal (W ω)))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro w
  dsimp only [avgX]
  rw [← mul_assoc]
  rw [ENNReal.ofReal_mul (hn ω)]

lemma Dom.add (h : Dom μ X W a p) (h' : Dom μ X U b p)
    (hx : Measurable X) (hw : Measurable W) : Dom μ X (fun ω => W ω + U ω) (a+b) p := by
  intro f hf
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h f hf) (h' f hf))
  rw [← lintegral_add_left (by fun_prop)]
  apply lintegral_mono
  intro ω
  dsimp only
  rw [← add_mul]
  exact mul_le_mul_left ENNReal.ofReal_add_le _

lemma Dom.times (h : Dom μ X W a p) {c : ℝ} (hc : 0 ≤ c) :
    Dom μ X (fun ω => c*W ω) (ENNReal.ofReal c*a) p := by
  intro f hf
  simp only [ENNReal.ofReal_mul hc,mul_assoc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (h f hf) _

lemma Dom.divsq (h : Dom μ X W a flat) :
    Dom μ (fun ω => -1/X ω) (fun ω => W ω/(X ω)^2) a flat := by
  have h' := h.recip flat_meas (b:=1) (g:=fun x => 1/x^2) (by fun_prop)
    (fun x => by positivity) (by intros; rw [one_mul,mul_comm]; exact le_rfl)
  simpa only [mul_one,← mul_div_assoc] using h'

lemma Dom.leftFlat (h : Dom μ X W a flat) (l : HasLaw μ X)
    (hx : Measurable X) (hw : Measurable W) (hn : ∀ ω, 0 ≤ W ω) :
    Dom (μ.prod μ) (avgX X) (fun z => W z.1) (a*ENNReal.ofReal 2) flat := by
  have e := h.pair l.dom hx hw measurable_const flat_meas std_meas hn
  simp only [mul_one] at e
  exact e.change flat_meas (Eventually.of_forall fun y => (mix_flat_std y).le)

lemma Dom.rightFlat (h : Dom μ X W a flat) (l : HasLaw μ X)
    (hx : Measurable X) (hw : Measurable W) :
    Dom (μ.prod μ) (avgX X) (fun z => W z.2) (a*ENNReal.ofReal 2) flat := by
  have e := l.dom.pair h hx measurable_const hw std_meas flat_meas (fun _ => zero_le_one)
  simp only [one_mul] at e
  exact e.change flat_meas (Eventually.of_forall fun y => by rw [mix_swap,mix_flat_std])

lemma Dom.leftTr (h : Dom μ X W a tr) (l : HasLaw μ X)
    (hx : Measurable X) (hw : Measurable W) (hn : ∀ ω, 0 ≤ W ω) :
    Dom (μ.prod μ) (fun z => -1/avgX X z) (fun z => W z.1/|avgX X z|)
      (a*ENNReal.ofReal 1.24) tr := by
  have e := h.pair l.dom hx hw measurable_const tr_meas std_meas hn
  simp only [mul_one] at e
  have he (y : ℝ) (hy : y ≠ 0) :
      mix tr std y * ENNReal.ofReal (1/|y|) ≤
      ENNReal.ofReal 1.24 * (ENNReal.ofReal (1/y^2)*tr (-1/y)) := by
    refine (mul_le_mul_left (mix_tr_std hy) _).trans_eq ?_
    rw [mul_assoc,mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/|y|),
      div_mul_div_comm,one_mul,← sq,sq_abs,mul_comm (tr _)]
  simpa only [← mul_div_assoc,mul_one] using
    e.recip tr_meas (g:=fun y => 1/|y|) (by fun_prop) (fun x => by positivity) he

lemma Dom.tr_mid (h : Dom μ X W a tr) :
    Dom μ X W (a*ENNReal.ofReal 27) mid := by
  apply h.change mid_meas
  filter_upwards with y
  rw [mid,den_mul _ _ (by norm_num)]
  exact den_mono (trial_bounds y).2

def halfD (x : ℝ) := √(D 1 x)/2
def halfI (x : ℝ) := 1/(2*√(D 1 x))

lemma Dom.r_mid (h : Dom μ X (fun ω => W ω^2) 1 flat) (l : HasLaw μ X)
    (hx : Measurable X) (hw : Measurable W) :
    Dom μ X W 1 mid := by
  intro f hf
  have hm : Measurable halfD := by unfold halfD D; fun_prop
  have hi : Measurable halfI := by unfold halfI D; fun_prop
  have e := h (fun x => ENNReal.ofReal (halfD x)*f x) (by fun_prop)
  have e' := l.dom (fun x => ENNReal.ofReal (halfI x)*f x) (by fun_prop)
  rw [one_mul] at e e' ⊢
  refine le_trans ?_ (le_trans (add_le_add e e') ?_)
  · rw [← lintegral_add_left (by fun_prop)]
    apply lintegral_mono
    intro ω
    dsimp only
    have hd := Real.sqrt_pos_of_pos (D_pos one_pos (X ω))
    rw [← mul_assoc,← mul_assoc, ← add_mul, ENNReal.ofReal_one,one_mul,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add
      (by unfold halfD; positivity) (by unfold halfI; positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    unfold halfD halfI
    field_simp
    nlinarith [sq_nonneg (W ω * √(D 1 (X ω))-1)]
  rw [← lintegral_add_left (by have := flat_meas; fun_prop)]
  apply le_of_eq
  apply lintegral_congr
  intro x
  have hd := Real.sqrt_pos_of_pos (D_pos one_pos x)
  rw [← mul_assoc,← mul_assoc,← add_mul]
  congr 1
  unfold flat std mid den halfI halfD
  have hp := D_pos one_pos x
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

structure Node (α : Type) where
  z : α → ℝ
  l : α → ℝ
  r : α → ℝ
  k : α → ℝ

def Leaf (x : Ω → ℝ) : Node Ω :=
  ⟨fun ω => 1/x ω,fun ω => 1/x ω,fun ω => |1/x ω|,fun ω => |1/x ω|⟩

def Node.pull {α : Type} (B : Node Ω) (e : α → Ω) : Node α :=
  ⟨B.z ∘ e,B.l ∘ e,B.r ∘ e,B.k ∘ e⟩

def rad (B : Node Ω) (w : Ω × Ω) := √((B.r w.1)^2+(B.r w.2)^2)/2

def pairCost (B : Node Ω) (w : Ω × Ω) := |B.l w.1| * rad B w

def Node.next (B : Node Ω) : Node (Ω × Ω) :=
  ⟨fun w => -1/avgX B.z w, fun w => B.l w.1/avgX B.z w,
   fun w => rad B w / |avgX B.z w|,
   fun w => B.k w.1 + pairCost B w / |avgX B.z w|⟩

def ca (j : ℕ) := ENNReal.ofReal (72*1.24^j)
def cb (j : ℕ) := ENNReal.ofReal (10000*1.24^j)

structure Valid (μ : Measure Ω) (B : Node Ω) (j : ℕ) : Prop where
  mz : Measurable B.z
  ml : Measurable B.l
  mr : Measurable B.r
  mK : Measurable B.k
  nr : ∀ ω, 0 ≤ B.r ω
  nk : ∀ ω, 0 ≤ B.k ω
  law : HasLaw μ B.z
  left : Dom μ B.z (fun ω => |B.l ω|) (ca j) tr
  square : Dom μ B.z (fun ω => (B.r ω)^2) 1 flat
  both : Dom μ B.z (fun ω => |B.l ω| * B.r ω) (cb j) flat

lemma HasLaw.sq (h : HasLaw μ X) : Dom μ X (fun ω => X ω ^ 2) 1 flat := by
  apply h.weight (g:=fun x => x^2) (by fun_prop) flat_meas
  intro y
  rw [one_mul,mul_comm,std,den_mul _ _ (sq_nonneg _)]
  apply den_mono
  unfold D
  field_simp
  <;> nlinarith

lemma HasLaw.abs (h : HasLaw μ X) : Dom μ X (fun ω => |X ω|) (ca 0) tr := by
  apply h.weight (g:=fun x => |x|) (by fun_prop) tr_meas
  intro y
  rw [mul_comm,std,den_mul _ _ (abs_nonneg _),ca,tr,den_mul _ _ (by positivity),pow_zero,mul_one]
  apply den_mono
  refine le_trans ?_ (trial_bounds y).1
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,Real.sq_sqrt (D_pos one_pos _).le]
  unfold D
  field_simp
  <;> nlinarith

lemma valid_leaf (h : HasLaw μ X) (hx : Measurable X) : Valid μ (Leaf X) 0 := by
  have hi := h.inv 1 (by norm_num)
  refine ⟨by simp only [Leaf]; fun_prop,by simp only [Leaf]; fun_prop,
    by simp only [Leaf]; fun_prop,by simp only [Leaf]; fun_prop,
    fun ω => abs_nonneg _, fun ω => abs_nonneg _, hi, hi.abs, ?_, ?_⟩
  · simpa only [Leaf,sq_abs] using hi.sq
  · simp only [Leaf,← sq,sq_abs]
    exact hi.sq.up (by norm_num [cb])

variable {B : Node Ω} {j : ℕ}

lemma Valid.mrad (h : Valid μ B j) : Measurable (rad B) := by
  have := h.mr
  unfold rad
  fun_prop

lemma Valid.mcost (h : Valid μ B j) : Measurable (pairCost B) :=
  (h.ml.comp measurable_fst).abs.mul h.mrad

lemma Valid.mavg (h : Valid μ B j) : Measurable (avgX B.z) := by
  have := h.mz
  unfold avgX
  fun_prop

lemma Valid.rad_dom (h : Valid μ B j) :
    Dom (μ.prod μ) (avgX B.z) (fun w => rad B w ^ 2) 1 flat := by
  have hm := h.mr.pow_const 2
  have hl := h.square.leftFlat h.law h.mz hm (fun _ => sq_nonneg _)
  have hr := h.square.rightFlat h.law h.mz hm
  have e := (hl.add hr h.mavg (hm.comp measurable_fst)).times (by norm_num : (0:ℝ)≤1/4)
  have hc : ENNReal.ofReal (1/4) * (1*ENNReal.ofReal 2+1*ENNReal.ofReal 2) = 1 := by
    rw [one_mul,← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hc] at e
  apply e.le
  intro w
  rw [rad, div_pow,Real.sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

lemma coeff_rec (j : ℕ) :
    ENNReal.ofReal (1/2)*(cb j*ENNReal.ofReal 2 +
      (ca j*ENNReal.ofReal 27*1)*ENNReal.ofReal 2) ≤ cb (j+1) := by
  unfold cb ca
  rw [mul_one,← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_succ]
  linarith [show 0 < (1.24:ℝ)^j by positivity]

lemma Valid.cost_dom (h : Valid μ B j) :
    Dom (μ.prod μ) (avgX B.z) (pairCost B) (cb (j+1)) flat := by
  have hl := h.both.leftFlat h.law h.mz (h.ml.abs.mul h.mr) (fun ω => mul_nonneg (abs_nonneg _) (h.nr ω))
  have hr := h.left.tr_mid.pair (h.square.r_mid h.law h.mz h.mr) h.mz h.ml.abs h.mr
    mid_meas mid_meas (fun _ => abs_nonneg _)
  have hr' := hr.change flat_meas (Eventually.of_forall mix_mid)
  have e := ((hl.add hr' h.mavg ((h.ml.abs.mul h.mr).comp measurable_fst)).times
    (by norm_num : (0:ℝ)≤1/2)).up (coeff_rec j)
  apply e.le
  intro w
  have h1 := h.nr w.1
  have h2 := h.nr w.2
  have hs : √((B.r w.1)^2+(B.r w.2)^2) ≤ B.r w.1+B.r w.2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  unfold pairCost rad
  linarith only [mul_le_mul_of_nonneg_left hs (abs_nonneg (B.l w.1))]

lemma Valid.next (h : Valid μ B j) : Valid (μ.prod μ) B.next (j+1) := by
  have mz := h.mavg
  have ml := h.ml
  have mr := h.mrad
  have mc := h.mcost
  have mk := h.mK
  refine ⟨?_,?_,?_,?_,?_,?_,(h.law.avg h.mz).inv (-1) (by norm_num),?_,?_,?_⟩
  · simp only [Node.next]; fun_prop
  · simp only [Node.next]; fun_prop
  · simp only [Node.next]; fun_prop
  · simp only [Node.next]; fun_prop
  · intro w; simp only [Node.next,rad]; positivity
  · intro w; have := h.nk w.1; simp only [Node.next,pairCost,rad]; positivity
  · have e := h.left.leftTr h.law h.mz h.ml.abs (fun _ => abs_nonneg _)
    have hc : ca j*ENNReal.ofReal 1.24 = ca (j+1) := by
      rw [ca,ca,← ENNReal.ofReal_mul (by positivity),pow_succ,mul_assoc]
    rw [hc] at e
    simpa only [Node.next,abs_div] using e
  · simpa only [Node.next,div_pow,sq_abs] using h.rad_dom.divsq
  · simp only [Node.next,abs_div,div_mul_div_comm,← sq,sq_abs]
    exact h.cost_dom.divsq

def cutoff (N : ℝ) : ℝ → ℝ≥0∞ :=
  (Icc (-(1/N)) (1/N)).indicator fun _ => ENNReal.ofReal N
def charge (N : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioc (1/N) N).indicator fun x => ENNReal.ofReal (1/x)

lemma cutoff_meas (N : ℝ) : Measurable (cutoff N) :=
  measurable_const.indicator measurableSet_Icc
lemma charge_meas (N : ℝ) : Measurable (charge N) := by
  unfold charge
  exact Measurable.indicator (by fun_prop) measurableSet_Ioc

lemma flat_le (x : ℝ) : flat x ≤ 1 := by
  rw [flat,den,ENNReal.ofReal_le_one]
  exact (div_le_iff₀ pi_pos).mpr (by linarith [Real.pi_gt_three])

lemma std_le (x : ℝ) : std x ≤ 1 :=
  le_trans (den_mono (by simpa using D_le one_pos x : D 1 x ≤ 1)) (flat_le x)

lemma cutoff_int {N : ℝ} (hn : 0 < N) :
    (∫⁻ x, std x * cutoff N x) ≤ ENNReal.ofReal 2 := by
  refine (lintegral_mono (g:=cutoff N) fun x => mul_le_of_le_one_left' (std_le x)).trans_eq ?_
  rw [cutoff, lintegral_indicator measurableSet_Icc, setLIntegral_const,Real.volume_Icc,
    ← ENNReal.ofReal_mul hn.le]
  congr 1
  field_simp
  <;> ring

lemma charge_int {N : ℝ} (hn : 1 ≤ N) :
    (∫⁻ x, charge N x) = ENNReal.ofReal (2*log N) := by
  have hp : 0 < N := by linarith
  have ht : 0 < 1/N := by positivity
  have hle : 1/N ≤ N := by rw [div_le_iff₀ hp]; nlinarith
  have hc : ContinuousOn (fun x : ℝ => 1/x) (Icc (1/N) N) :=
    continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (ht.trans_le hx.1))
  have hi : IntegrableOn (fun x : ℝ => 1/x) (Ioc (1/N) N) volume := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he := integral_one_div_of_pos ht hp
  rw [intervalIntegral.integral_of_le hle,show N/(1/N) = N*N by field_simp, Real.log_mul hp.ne' hp.ne',
    ← two_mul] at he
  rw [charge,lintegral_indicator measurableSet_Ioc,← he,
    ofReal_integral_eq_lintegral_ofReal hi]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact (one_div_pos.mpr (ht.trans hx.1)).le

lemma both_charge {N : ℝ} (hn : 1 ≤ N) :
    (∫⁻ x, flat x * (charge N x + charge N (-x))) ≤ ENNReal.ofReal (4*log N) := by
  have ht := Real.log_nonneg hn
  refine (lintegral_mono (g:=fun x => charge N x+charge N (-x))
    fun x => mul_le_of_le_one_left' (flat_le x)).trans_eq ?_
  rw [lintegral_add_left (charge_meas N),lintegral_neg_eq_self,charge_int hn,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

lemma cap_point {N : ℝ} (hn : 1 ≤ N) (x w : ℝ) :
    ENNReal.ofReal (min N (w/|x|)) ≤ cutoff N x + cutoff N (1/x) +
      ENNReal.ofReal w * (charge N x + charge N (-x)) := by
  have hp : 0 < N := by linarith
  have ha : ENNReal.ofReal (min N (w/|x|)) ≤ ENNReal.ofReal N :=
    ENNReal.ofReal_le_ofReal (min_le_left _ _)
  by_cases hx : |x| ≤ 1/N
  · rw [cutoff,indicator_of_mem (show x ∈ Icc _ _ from abs_le.mp hx)]
    exact ha.trans (le_self_add.trans le_self_add)
  have h0 := (by positivity : 0 < 1/N).trans (lt_of_not_ge hx)
  by_cases hu : N < |x|
  · have hy : 1/x ∈ Icc (-(1/N)) (1/N) := by
      rw [Set.mem_Icc,← abs_le,abs_div,abs_one]
      exact one_div_le_one_div_of_le hp hu.le
    rw [cutoff,indicator_of_mem hy]
    exact ha.trans (le_add_self.trans le_self_add)
  have hc : |x| ∈ Ioc (1/N) N := ⟨lt_of_not_ge hx,le_of_not_gt hu⟩
  have he : ENNReal.ofReal (1/|x|) ≤ charge N x+charge N (-x) := by
    have e : charge N |x| = ENNReal.ofReal (1/|x|) := indicator_of_mem hc _
    rw [← e]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; exact le_self_add
    · rw [abs_of_nonpos h]; exact le_add_self
  refine le_trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)) ((show _ ≤ _ from ?_).trans le_add_self)
  rw [show w/|x| = w*(1/|x|) by ring,ENNReal.ofReal_mul' (by positivity)]
  exact mul_le_mul_right he _

lemma Dom.cap {N u : ℝ} (hn : 1 ≤ N) (hu : 0 ≤ u)
    (h : Dom μ X W (ENNReal.ofReal u) flat) (l : HasLaw μ X) (hx : Measurable X) :
    (∫⁻ ω, ENNReal.ofReal (min N (W ω/|X ω|)) ∂μ) ≤ ENNReal.ofReal (4+u*(4*log N)) := by
  have hp : 0 < N := by linarith
  have ht := Real.log_nonneg hn
  have hc := cutoff_meas N
  have hd := charge_meas N
  refine (lintegral_mono (fun ω => cap_point hn (X ω) (W ω))).trans ?_
  rw [lintegral_add_left (by fun_prop),lintegral_add_left (by fun_prop),l _ hc,
    (l.inv 1 (by norm_num)) _ hc,ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_mul hu]
  apply add_le_add
  · refine (add_le_add (cutoff_int hp) (cutoff_int hp)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  exact (h (fun x => charge N x + charge N (-x)) (by fun_prop)).trans
    (mul_le_mul_right (both_charge hn) _)

def termK (j : ℕ) (N : ℝ) := 4+10000*1.24^j*(4*log N)
def budget (j : ℕ) (N : ℝ) := ((j:ℝ)+1)*termK j N
def Cost (μ : Measure Ω) (B : Node Ω) (j : ℕ) :=
  ∀ N : ℝ, 1 ≤ N →
    (∫⁻ ω, ENNReal.ofReal (min N (B.k ω)) ∂μ) ≤ ENNReal.ofReal (budget j N)

lemma cost_leaf (h : HasLaw μ X) (hx : Measurable X) : Cost μ (Leaf X) 0 := by
  intro N hN
  have l := h.inv 1 (by norm_num)
  have hh := (l.sq.up (by norm_num : (1:ℝ≥0∞) ≤ ENNReal.ofReal (10000*1.24^0))).cap hN
    (by norm_num) l (by fun_prop)
  have he (y : ℝ) : y^2/|y| = |y| := by
    rw [← sq_abs,sq,mul_self_div_self]
  simp only [he] at hh
  simpa only [Leaf,budget,termK,Nat.cast_zero,zero_add,one_mul] using hh

lemma termK_nn {N : ℝ} (h : 1 ≤ N) (j : ℕ) : 0 ≤ termK j N := by
  have := Real.log_nonneg h
  unfold termK
  positivity

lemma Valid.cost_next [IsProbabilityMeasure μ] (h : Valid μ B j)
    (hc : Cost μ B j) : Cost (μ.prod μ) B.next (j+1) := by
  intro N hN
  have h1 : (∫⁻ w : Ω × Ω, ENNReal.ofReal (min N (B.k w.1)) ∂μ.prod μ) ≤
      ENNReal.ofReal (budget j N) := by
    have hm := h.mK
    rw [lintegral_prod _ (by fun_prop)]
    simpa using hc N hN
  have h2 := h.cost_dom.cap hN (by positivity) (h.law.avg h.mz) h.mavg
  refine le_trans ?_ (le_trans (add_le_add h1 h2) ?_)
  · have hm := h.mK
    rw [← lintegral_add_left (by fun_prop)]
    apply lintegral_mono
    intro w
    have hn := h.nk w.1
    have hu : 0 ≤ pairCost B w/|avgX B.z w| := by unfold pairCost rad; positivity
    dsimp only [Node.next]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    simp only [min_def]
    split_ifs <;> linarith
  have hp := termK_nn hN j
  change ENNReal.ofReal (budget j N) + ENNReal.ofReal (termK (j+1) N) ≤ _
  rw [← ENNReal.ofReal_add (by unfold budget; positivity) (termK_nn hN _)]
  apply ENNReal.ofReal_le_ofReal
  have hm : termK j N ≤ termK (j+1) N := by
    have := Real.log_nonneg hN
    unfold termK
    gcongr
    all_goals norm_num
  unfold budget
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (j:ℝ)+1)]

variable {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'} {e : Ω' ≃ᵐ Ω}

lemma HasLaw.pull (h : HasLaw μ X) (he : MeasurePreserving e μ' μ) :
    HasLaw μ' (X ∘ e) := by
  intro f hf
  exact (he.lintegral_map_equiv (fun ω => f (X ω))).symm.trans (h f hf)

lemma Dom.pull (h : Dom μ X W a p) (he : MeasurePreserving e μ' μ) :
    Dom μ' (X ∘ e) (W ∘ e) a p := by
  intro f hf
  exact le_trans (le_of_eq (he.lintegral_map_equiv (fun ω => ENNReal.ofReal (W ω)*f (X ω))).symm) (h f hf)

lemma Valid.pull (h : Valid μ B j) (he : MeasurePreserving e μ' μ) :
    Valid μ' (B.pull e) j :=
  ⟨h.mz.comp he.measurable,h.ml.comp he.measurable,h.mr.comp he.measurable,h.mK.comp he.measurable,
    fun ω => h.nr (e ω),fun ω => h.nk (e ω),h.law.pull he,h.left.pull he,h.square.pull he,h.both.pull he⟩

lemma Cost.pull (h : Cost μ B j) (he : MeasurePreserving e μ' μ) :
    Cost μ' (B.pull e) j := by
  intro N hN
  exact le_trans (le_of_eq (he.lintegral_map_equiv (fun ω => ENNReal.ofReal (min N (B.k ω)))).symm) (h N hN)

abbrev noise := cauchyMeasure 0 (Real.toNNReal (1/√2))
abbrev lawVec (ι : Type) [Fintype ι] := Measure.pi fun _ : ι => noise

lemma law_single : HasLaw noise (fun x => √2*x) := by
  intro f hf
  have hr : 0 < (1:ℝ)/√2 := by positivity
  have h0 : Real.toNNReal (1/√2) ≠ 0 := (Real.toNNReal_pos.mpr hr).ne'
  rw [noise,cauchyMeasure_of_scale_ne_zero _ h0,lintegral_withDensity_eq_lintegral_mul volume
    (measurable_cauchyPDF _ _) (by fun_prop),scale_lin hr]
  apply lintegral_congr
  intro y
  simp only [Pi.mul_apply,show √2 * (1/√2*y) = y by field_simp]
  rw [← mul_assoc]
  congr 1
  rw [cauchyPDF,← ENNReal.ofReal_mul hr.le,cauchyPDFReal_def',NNReal.coe_inv,Real.coe_toNNReal _ hr.le,
    sub_zero,mul_div_cancel_left₀ _ hr.ne', std,den,D]
  congr 1
  field_simp
  <;> ring

variable {κ σ : Type} [Fintype κ] [Fintype σ]

def rearr (e : σ ≃ κ) : (κ → ℝ) ≃ᵐ (σ → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e.symm

lemma rearr_mp (e : σ ≃ κ) : MeasurePreserving (rearr e) (lawVec κ) (lawVec σ) :=
  measurePreserving_piCongrLeft (fun _ => noise) e.symm

lemma rearr_apply (e : σ ≃ κ) (v : κ → ℝ) (i : σ) : rearr e v i = v (e i) := by
  simp [rearr,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply,eq_rec_constant]

def splitV (e : σ ⊕ σ ≃ κ) : (κ → ℝ) ≃ᵐ (σ → ℝ) × (σ → ℝ) :=
  (rearr e).trans (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ))

lemma split_mp (e : σ ⊕ σ ≃ κ) : MeasurePreserving (splitV e) (lawVec κ)
    ((lawVec σ).prod (lawVec σ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ => noise)).comp (rearr_mp e)

lemma split_left (e : σ ⊕ σ ≃ κ) (v : κ → ℝ) (i : σ) :
    (splitV e v).1 i = v (e (Sum.inl i)) := rearr_apply e _ _
lemma split_right (e : σ ⊕ σ ≃ κ) (v : κ → ℝ) (i : σ) :
    (splitV e v).2 i = v (e (Sum.inr i)) := rearr_apply e _ _

def avgPot (v : κ → ℝ) := √2 * ((∑ i, v i)/size κ)

lemma avg_meas : Measurable (avgPot (κ:=κ)) := by unfold avgPot; fun_prop

lemma law_mean (κ : Type) [iκ : Fintype κ] {n : ℕ} (hn : Fintype.card κ = 2^n) :
    HasLaw (lawVec κ) avgPot := by
  induction n generalizing κ with
  | zero =>
    obtain ⟨i,h⟩ := Fintype.card_eq_one_iff.mp (by simpa using hn)
    letI : Unique κ := ⟨⟨i⟩,h⟩
    have he : iκ = Unique.fintype := Subsingleton.elim _ _
    subst iκ
    have e := law_single.pull (measurePreserving_funUnique noise κ)
    have hu : (avgPot (κ:=κ)) = (fun x => √2*x) ∘ MeasurableEquiv.funUnique κ ℝ := by
      ext v
      simp [avgPot, size, Fintype.sum_unique]
    rw [hu]
    exact e
  | succ n ih =>
    let σ := Fin (2^n)
    let e : σ ⊕ σ ≃ κ := Fintype.equivOfCardEq (by simp [σ,hn,pow_succ,mul_two])
    have h := (((ih σ (Fintype.card_fin _)).avg avg_meas).pull (split_mp e))
    have he : avgPot (κ:=κ) = avgX avgPot ∘ splitV e := by
      funext v
      have hc : size κ = 2*size σ := by rw [← size_pair,size,size,Fintype.card_congr e]
      rw [avgPot,hc, ← e.sum_comp v,Fintype.sum_sum_type]
      simp only [Function.comp_apply,avgX,avgPot,split_left,split_right]
      ring
    rw [he]
    exact h

abbrev Input (ι : Type) (j : ℕ) := Base j × ι → ℝ

def pots {d : ℕ} (v : Input κ d) (x : Base d) := avgPot (fun i => v (x,i))

def tree (κ : Type) [Fintype κ] : (d : ℕ) → Node (Input κ d)
  | 0 => Leaf (fun v => pots v 0)
  | d+1 => (tree κ d).next.pull (splitV (joinV d κ))

lemma seed_law {n : ℕ} (hn : Fintype.card κ = 2^n) :
    HasLaw (lawVec (Base 0 × κ)) (fun v => pots v 0) := by
  let e : κ ≃ Base 0 × κ := ⟨fun i => (0,i),Prod.snd,fun _ => rfl,
    fun p => Prod.ext (Subsingleton.elim _ _) rfl⟩
  have he : (fun v : Input κ 0 => pots v 0) = avgPot ∘ rearr e := by
    ext v
    simp only [pots,avgPot,Function.comp_apply,rearr_apply,e,Equiv.coe_fn_mk]
  rw [he]
  exact (law_mean κ hn).pull (rearr_mp e)

lemma pots_meas {d : ℕ} (x : Base d) : Measurable (fun v : Input κ d => pots v x) :=
  avg_meas.comp (measurable_pi_lambda _ fun i => measurable_pi_apply (x,i))

lemma tree_law {n : ℕ} (hn : Fintype.card κ = 2^n) (d : ℕ) :
    Valid (lawVec (Base d × κ)) (tree κ d) d ∧ Cost (lawVec (Base d × κ)) (tree κ d) d := by
  induction d with
  | zero =>
    rw [tree]
    exact ⟨valid_leaf (seed_law hn) (pots_meas _),cost_leaf (seed_law hn) (pots_meas _)⟩
  | succ d ih =>
    rw [tree]
    exact ⟨ih.1.next.pull (split_mp _),(ih.1.cost_next ih.2).pull (split_mp _)⟩

def phase : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | d+1 => ((phase d).2,-(phase d).1)

lemma phases (d : ℕ) :
    (-1:ℝ)^d*(phase d).1 = -(phase d).1 ∧ (-1:ℝ)^d*(phase d).2 = (phase d).2 := by
  induction d with
  | zero => norm_num [phase]
  | succ d h =>
    simp only [phase,pow_succ]
    constructor <;> linarith [h.1,h.2]

def glue {d : ℕ} (x y : Base d → ℝ) (i : Base (d+1)) :=
  Sum.elim x y ((joinB d).symm i)

@[simp] lemma glue_l {d : ℕ} (x y : Base d → ℝ) (i : Base d) :
    glue x y (consB 0 i) = x i := by
  change Sum.elim x y ((joinB d).symm (joinB d (Sum.inl i))) = _
  simp

@[simp] lemma glue_r {d : ℕ} (x y : Base d → ℝ) (i : Base d) :
    glue x y (consB 1 i) = y i := by
  change Sum.elim x y ((joinB d).symm (joinB d (Sum.inr i))) = _
  simp

lemma cons_cases {d : ℕ} (i : Base (d+1)) :
    (∃ x, i = consB 0 x) ∨ (∃ x, i = consB 1 x) := by
  obtain ⟨b,x,rfl⟩ := base_cases i
  rcases bit_cases b with rfl|rfl
  · exact Or.inl ⟨x,rfl⟩
  · exact Or.inr ⟨x,rfl⟩

def av {d : ℕ} (x : Base d → ℝ) := (∑ i, x i)/2^d
def mag {d : ℕ} (x : Base d → ℝ) := √(∑ i, x i ^ 2)
def pp {d : ℕ} (x : Base d → ℝ) (i : Base d) := ∑ j, proj d (i-j)*x j
def err {d : ℕ} (x u : Base d → ℝ) (f : ℝ) (i : Base d) :=
  x i * u i - if i = 0 then f else 0

lemma av_glue {d : ℕ} (x y : Base d → ℝ) : av (glue x y) = (av x+av y)/2 := by
  rw [av,base_sum]
  simp only [glue_l,glue_r,av,pow_succ]
  ring

lemma pp_glue {d : ℕ} (x y : Base d → ℝ) (i : Base (d+1)) :
    pp (glue x y) i = glue (pp x) (pp y) i + (-1:ℝ)^(d+1)*av (glue x y) := by
  rw [av_glue]
  rcases cons_cases i with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    simp only [glue_l,glue_r,pp,av] <;> rw [base_sum] <;>
    simp [proj_cons,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,pow_succ] <;> ring

lemma err_glue {d : ℕ} (x y u v : Base d → ℝ) (f : ℝ) :
    err (glue x y) (glue u v) f = glue (err x u f) (err y v 0) := by
  funext i
  rcases cons_cases i with ⟨i,rfl⟩|⟨i,rfl⟩
  · have he : consB 0 i = 0 ↔ i = 0 := by
      rw [← zero_cons d]
      constructor
      · intro h; exact Sum.inl.inj ((joinB d).injective (a₁:=Sum.inl i) (a₂:=Sum.inl 0) h)
      · rintro rfl; rfl
    simp [err,he]
  · have he : consB 1 i ≠ 0 := by
      intro h
      have hx := congrFun h 0
      simp [consB] at hx
    simp [err,he]

lemma mag_sq {d : ℕ} (x : Base d → ℝ) : mag x ^ 2 = ∑ i, x i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma mag_glue {d : ℕ} {x y : Base d → ℝ} {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hx : mag x ≤ a+b) (hy : mag y ≤ c) :
    mag (glue x y) ≤ a+√(b^2+c^2) := by
  have h : b ≤ √(b^2+c^2) := by
    apply Real.le_sqrt hb (by positivity) |>.mpr
    exact le_add_of_nonneg_right (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mag_sq, base_sum]
  simp only [glue_l,glue_r,← mag_sq]
  have hu := pow_le_pow_left₀ (show 0 ≤ mag x from sqrt_nonneg _) hx 2
  have hv := pow_le_pow_left₀ (show 0 ≤ mag y from sqrt_nonneg _) hy 2
  nlinarith [Real.sq_sqrt (show 0 ≤ b^2+c^2 by positivity),mul_le_mul_of_nonneg_left h ha]

def output (d : ℕ) (z l f v : ℝ) := z*v + l*f/2^d

def Sol {d : ℕ} (x : Base d → ℝ) (z l r k : ℝ) :=
  ∀ f v : ℝ, ∃ u : Base d → ℝ,
    mag u ≤ k*|f|+2^d*r*|v| ∧
    av u = (phase d).1*v+(phase d).2*output d z l f v ∧
    av (err x u f) = (phase d).2*v-(phase d).1*output d z l f v ∧
    (∀ i, pp u i = u i - (phase d).1*v) ∧
    (∀ i, pp (err x u f) i = (phase d).2*v)

lemma sol_leaf (x : Base 0 → ℝ) (hx : x 0 ≠ 0) :
    Sol x (1/x 0) (1/x 0) |1/x 0| |1/x 0| := by
  intro f v
  let u := fun _ : Base 0 => (1/x 0)*v + (1/x 0)*f
  have he : err x u f = fun _ => v := by
    funext i
    rw [Subsingleton.elim i 0,err,if_pos rfl]
    unfold u
    field_simp
    <;> ring
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · simp only [mag,u,Finset.sum_const, Finset.card_univ,card_base,pow_zero,one_smul,
      Real.sqrt_sq_eq_abs,one_mul]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,add_comm])
  · simp [av,u,phase,output]
  · rw [he]; simp [av,phase]
  · intro i; simp [pp,u,proj,phase]
  · intro i; rw [he]; simp [pp,proj,phase]

def common (d : ℕ) (y l f v : ℝ) := (v-l*f/2^(d+1))/y

lemma out_next (d : ℕ) (y l f v : ℝ) :
    output (d+1) (-1/y) (l/y) f v = - common d y l f v := by
  unfold output common
  ring

lemma out_avg (d : ℕ) (z z' l l' f v : ℝ) (hy : (z+z')/2 ≠ 0) :
    (output d z l f (common d ((z+z')/2) l f v) +
     output d z' l' 0 (common d ((z+z')/2) l f v))/2 = v := by
  let c := common d ((z+z')/2) l f v
  have e : (z+z')/2*c = v-l*f/2^(d+1) := mul_div_cancel₀ _ hy
  rw [pow_succ] at e
  unfold output
  change (z*c+_+(z'*c+_))/2 = _
  linear_combination e

lemma mag_merge {d : ℕ} {u u' : Base d → ℝ} {k r r' : ℝ}
    (hk : 0 ≤ k) (hr : 0 ≤ r) (y l f v : ℝ)
    (hu : mag u ≤ k*|f|+2^d*r*|common d y l f v|)
    (hu' : mag u' ≤ 2^d*r'*|common d y l f v|) :
    mag (glue u u') ≤
      (k+|l| * (√(r^2+r'^2)/2)/|y|) * |f| + 2^(d+1)*(√(r^2+r'^2)/2/|y|) * |v| := by
  refine (mag_glue (by positivity) (by positivity) hu hu').trans ?_
  let t := common d y l f v
  have e : (2^d*r*|t|)^2+(2^d*r'*|t|)^2 = (2^d*|t|)^2*(r^2+r'^2) := by ring
  rw [e, Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  have he : |t| ≤ (|v| + |l| * |f|/2^(d+1))/|y| := by
    unfold t common; rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    exact (abs_sub _ _).trans_eq (by rw [abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^(d+1))])
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^d)) (sqrt_nonneg _))).trans_eq ?_
  by_cases hy : y = 0
  · simp [hy]
  rw [pow_succ]
  field_simp <;> ring

lemma sol_merge {d : ℕ} {x x' : Base d → ℝ} {z l r k z' l' r' k' : ℝ}
    (hx : Sol x z l r k) (hx' : Sol x' z' l' r' k') (hk : 0 ≤ k) (hr : 0 ≤ r)
    (hy : (z+z')/2 ≠ 0) :
    Sol (glue x x') (-1/((z+z')/2)) (l/((z+z')/2))
      (√(r^2+r'^2)/2 / |(z+z')/2|)
      (k + |l| * (√(r^2+r'^2)/2) / |(z+z')/2|) := by
  intro f v
  let c := common d ((z+z')/2) l f v
  obtain ⟨u,hm,ha,hb,hp,hq⟩ := hx f c
  obtain ⟨u',hm',ha',hb',hp',hq'⟩ := hx' 0 c
  simp only [abs_zero,mul_zero,zero_add] at hm'
  have he : (output d z l f c+output d z' l' 0 c)/2 = v := out_avg _ _ _ _ _ _ _ hy
  have h1 : av (glue u u') = (phase d).1*c + (phase d).2*v := by
    rw [av_glue,ha,ha']
    linear_combination (phase d).2 * he
  have h2 : av (glue (err x u f) (err x' u' 0)) = (phase d).2*c - (phase d).1*v := by
    rw [av_glue,hb,hb']
    linear_combination -(phase d).1 * he
  refine ⟨glue u u', mag_merge hk hr _ _ _ _ hm hm',?_,?_,?_,?_⟩
  · rw [h1,phase,out_next]; dsimp only [c]; ring
  · rw [err_glue,h2,phase,out_next]; dsimp only [c]; ring
  · intro i
    have ep : glue (pp u) (pp u') i = glue u u' i-(phase d).1*c := by
      rcases cons_cases i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> simp [hp,hp']
    rw [pp_glue,ep,h1,pow_succ,phase]
    dsimp only
    linear_combination -c*(phases d).1-v*(phases d).2
  · intro i
    have eq : glue (pp (err x u f)) (pp (err x' u' 0)) i = (phase d).2*c := by
      rcases cons_cases i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> simp [hq,hq']
    rw [err_glue,pp_glue,eq,h2,pow_succ,phase]
    dsimp only
    linear_combination v*(phases d).1-c*(phases d).2

lemma pots_split {d : ℕ} (v : Input κ (d+1)) :
    pots v = glue (pots (splitV (joinV d κ) v).1) (pots (splitV (joinV d κ) v).2) := by
  funext i
  rcases cons_cases i with ⟨i,rfl⟩|⟨i,rfl⟩ <;>
    simp only [glue_l,glue_r,pots,split_left,split_right,joinV_l,joinV_r]

def Solved {d : ℕ} (v : Input κ d) :=
  let B := tree κ d
  Sol (pots v) (B.z v) (B.l v) (B.r v) (B.k v)

lemma tree_sol {n : ℕ} (hn : Fintype.card κ = 2^n) (d : ℕ) :
    ∀ᵐ v ∂lawVec (Base d × κ), Solved v := by
  induction d with
  | zero =>
    filter_upwards [(seed_law hn).ne (pots_meas _)] with v hv
    exact sol_leaf (pots v) hv
  | succ d ih =>
    let μ := lawVec (Base d × κ)
    let B := tree κ d
    have h : Valid μ B d := (tree_law hn d).1
    have hl : ∀ᵐ w ∂μ.prod μ, Solved w.1 :=
      (measurePreserving_fst (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae ih
    have hr : ∀ᵐ w ∂μ.prod μ, Solved w.2 :=
      (measurePreserving_snd (μ:=μ) (ν:=μ)).quasiMeasurePreserving.ae ih
    have hy := (h.law.avg h.mz).ne h.mavg
    filter_upwards [(split_mp (joinV d κ)).quasiMeasurePreserving.ae (hl.and (hr.and hy))]
      with v hv
    unfold Solved
    rw [pots_split,tree]
    exact sol_merge hv.1 hv.2.1 (h.nk _) (h.nr _) hv.2.2

lemma root_sol {d : ℕ} (hd : Odd d) {v : Input κ d} (h : Solved v) :
    ∃ u : Base d → ℝ, mag u ≤ (tree κ d).k v ∧ pp u = u ∧ pp (err (pots v) u 1) = 0 := by
  obtain ⟨u,hu,_,_,hp,hq⟩ := h 1 0
  refine ⟨u,by simpa using hu,funext fun i => ?_,funext fun i => ?_⟩
  · simpa using hp i
  · simpa using hq i

variable {n : ℕ} {L P : ComplexMatrix n} {v : Sites n} {δ : ℝ}

def len (z : Fin n → ℂ) := √(∑ i, ‖z i‖^2)

lemma len_nn (z : Fin n → ℂ) : 0 ≤ len z := sqrt_nonneg _

lemma len_sq (z : Fin n → ℂ) : len z ^ 2 = ∑ i, ‖z i‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma len_cs (x y : Fin n → ℂ) : ‖star x ⬝ᵥ y‖ ≤ len x * len y := by
  rw [dotProduct]
  refine (norm_sum_le _ _).trans ?_
  simp only [Pi.star_apply,norm_mul,norm_star]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

lemma len_le {x y : Fin n → ℂ} {c : ℝ} (hc : 0 < c)
    (h : c*len x^2 ≤ ‖star x ⬝ᵥ y‖) : c*len x ≤ len y := by
  rcases (len_nn x).eq_or_lt with hz|hz
  · rw [← hz,mul_zero]; exact len_nn _
  apply le_of_mul_le_mul_left _ hz
  exact le_trans (le_of_eq (by ring : len x*(c*len x) = c*len x^2)) (h.trans (len_cs x y))

lemma im_sh' (v : Sites n) (δ : ℝ) (x : Fin n → ℂ) :
    (star x ⬝ᵥ sh v δ *ᵥ x).im = δ*len x^2 := by rw [len_sq,im_sh]

lemma compressed {z b : Fin n → ℂ} (h : Cut L P) (hδ : 0 < δ)
    (hz : P *ᵥ z = z) (he : P *ᵥ (sh v δ *ᵥ z) = P *ᵥ b) :
    δ*len z ≤ len b := by
  apply len_le hδ
  rw [← im_sh',← dot_proj h.herm hz,he,dot_proj h.herm hz]
  exact Complex.im_le_norm _

lemma compressed_real {z b w : Fin n → ℂ} (h : Cut L P) (hδ : 0 < δ)
    (hz : P *ᵥ z = z) (he : P *ᵥ (sh v δ *ᵥ z) = P *ᵥ b)
    (hw : P *ᵥ w = w) (hs : P *ᵥ (diagV v *ᵥ w) = P *ᵥ b) :
    len z ≤ len w := by
  have hx : P *ᵥ (w-z) = w-z := by rw [mulVec_sub,hw,hz]
  have h1 : P *ᵥ (diagV v *ᵥ (w-z)) = ((δ:ℂ)*Complex.I) • z := by
    rw [sh,add_mulVec,smul_mulVec,one_mulVec,mulVec_add,mulVec_smul,hz] at he
    rw [mulVec_sub,mulVec_sub,hs,← he,add_sub_cancel_left]
  have h2 := im_sh' v 0 (w-z)
  have h0 : sh v 0 = diagV v := by simp [sh]
  rw [h0,zero_mul,← dot_proj h.herm hx,h1,dotProduct_smul,smul_eq_mul,
    Complex.mul_im,Complex.mul_re,Complex.mul_im] at h2
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,
    zero_mul,sub_zero,mul_one,zero_add,add_zero] at h2
  have h3 := (mul_eq_zero.mp h2).resolve_left hδ.ne'
  have h4 : (star z ⬝ᵥ z).re = len z ^ 2 := by
    rw [len_sq,dotProduct,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.star_apply, RCLike.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [star_sub,sub_dotProduct,Complex.sub_re,h4,sub_eq_zero] at h3
  rw [← one_mul (len z)]
  apply len_le one_pos
  rw [one_mul,← h3,star_dotProduct z w,norm_star]
  exact Complex.re_le_norm _

def colG (L P : ComplexMatrix n) (v : Sites n) (δ : ℝ) (o : Fin n) :=
  limitG L P (sh v δ) *ᵥ Pi.single o 1

lemma col_proj (h : Cut L P) (v : Sites n) (δ : ℝ) (o : Fin n) :
    P *ᵥ colG L P v δ o = colG L P v δ o := by
  rw [colG,mulVec_mulVec,fixed h]

lemma col_eqn (h : Cut L P) (v : Sites n) (hδ : 0 < δ) (o : Fin n) :
    P *ᵥ (sh v δ *ᵥ colG L P v δ o) = P *ᵥ Pi.single o 1 := by
  rw [colG,mulVec_mulVec,mulVec_mulVec,h.eqn v hδ]

lemma col_im (h : Cut L P) (v : Sites n) (hδ : 0 < δ) (o : Fin n) :
    -(limitG L P (sh v δ) o o).im = δ * len (colG L P v δ o)^2 := by
  rw [← im_sh',← dot_proj h.herm (col_proj h _ _ _),col_eqn h _ hδ,dot_proj h.herm (col_proj h _ _ _),
    dotProduct_single,mul_one,Pi.star_apply,RCLike.star_def,Complex.conj_im]
  simp [colG,Matrix.mulVec,dotProduct,Pi.single_apply]

def point (d : ℕ) : Base d → ℝ := fun x => if x = 0 then 1 else 0

def emb0 {d : ℕ} (c : ℝ) (u : Base d → ℝ) (x : Base d) :=
  ((c*u x / size (Fiber d) : ℝ):ℂ)
def emb {d : ℕ} (c : ℝ) (u : Base d → ℝ) := constV (emb0 c u)

lemma project_emb {d : ℕ} (c : ℝ) (u : Base d → ℝ) :
    project (emb0 c u) = emb0 c (pp u) := by
  funext x
  simp only [project,emb0,pp,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_sum,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma emb_fixed {d : ℕ} (c : ℝ) {u : Base d → ℝ} (hu : pp u = u) :
    projC d *ᵥ emb c u = emb c u := by
  rw [emb,projC_vec,vavg_const,project_emb,hu]

lemma emb_len {d : ℕ} (c : ℝ) (hc : 0 ≤ c) (u : Base d → ℝ) :
    √(size (Fiber d))*len (emb c u) = c * mag u := by
  have hm : 0 < size (Fiber d) := by unfold size; positivity
  apply (sq_eq_sq₀ (mul_nonneg (sqrt_nonneg _) (len_nn _))
    (mul_nonneg hc (show 0 ≤ mag u from sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hm.le,len_sq,mul_pow,mag_sq,ind_sum]
  simp only [emb,constV_at,emb0,Complex.norm_real,Real.norm_eq_abs,sq_abs,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,div_pow,mul_pow,← Finset.mul_sum,← Finset.sum_div]
  change size (Fiber d) * (size (Fiber d) * _) = _
  field_simp

lemma point_mag (d : ℕ) : mag (point d) = 1 := by
  simp [mag,point,ite_pow]

lemma vavg_e (d : ℕ) :
    vavg (d:=d) (Pi.single (origin d) 1) = emb0 1 (point d) := by
  funext x
  have eq (s : Fiber d) : atV x s = origin d ↔ x = 0 ∧ s = 0 := by
    change index d (x,s) = index d (0,0) ↔ _
    simp
  simp only [vavg,Pi.single_apply,eq,emb0,point]
  by_cases hx : x = 0 <;> simp [hx]

lemma vavg_diag {d : ℕ} (w : Sites (Size d)) (u : Base d → ℝ) :
    vavg (diagV w *ᵥ emb (√2) u) =
      emb0 1 (fun x => pots (rearr (index d) w) x * u x) := by
  funext x
  simp only [vavg,diagV,mulVec_diagonal,emb,constV_at]
  simp only [emb0,pots,avgPot,rearr_apply,atV,
    ← Finset.sum_mul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_one]
  ring

lemma proj_rhs {d : ℕ} :
    projC d *ᵥ emb 1 (point d) = projC d *ᵥ Pi.single (origin d) 1 := by
  rw [projC_vec,projC_vec,vavg_e,emb,vavg_const]

lemma proj_err {d : ℕ} (w : Sites (Size d)) {u : Base d → ℝ}
    (he : pp (err (pots (rearr (index d) w)) u 1) = 0) :
    projC d *ᵥ (diagV w *ᵥ emb (√2) u) = projC d *ᵥ Pi.single (origin d) 1 := by
  rw [projC_vec,projC_vec,vavg_diag,vavg_e,project_emb,project_emb]
  have h : pp (fun x => pots (rearr (index d) w) x * u x) = pp (point d) := by
    funext i
    have h0 := congrFun he i
    simp only [pp,err,mul_sub,Finset.sum_sub_distrib,Pi.zero_apply,sub_eq_zero] at h0
    exact h0
  rw [h]

def delta (d : ℕ) := pin d/√2
lemma delta_pos (d : ℕ) : 0 < delta d := div_pos (pin_pos d) (by positivity)

def limZ {d : ℕ} (w : Sites (Size d)) :=
  colG (core d) (projC d) w (delta d) (origin d)

lemma projected_bound {d : ℕ} (hd : Odd d) (w : Sites (Size d))
    (hs : Solved (rearr (index d) w)) :
    √(size (Fiber d))*len (limZ w) ≤
      √2 * min ((2:ℝ)^d) ((tree (Fiber d) d).k (rearr (index d) w)) := by
  have hz : projC d *ᵥ limZ w = limZ w := col_proj (core_cut hd) w _ _
  have he : projC d *ᵥ (sh w (delta d) *ᵥ limZ w) = projC d *ᵥ Pi.single (origin d) 1 :=
    col_eqn (core_cut hd) w (delta_pos d) _
  have hcap := compressed (core_cut hd) (delta_pos d) hz (he.trans proj_rhs.symm)
  obtain ⟨u,hu,hp,hq⟩ := root_sol hd hs
  have hk := compressed_real (core_cut hd) (delta_pos d) hz he (emb_fixed (√2) hp) (proj_err w hq)
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ √(2:ℝ))]
  apply le_min
  · have ht := mul_le_mul_of_nonneg_left hcap (sqrt_nonneg (size (Fiber d)))
    rw [emb_len _ zero_le_one,point_mag,delta,pin] at ht
    field_simp at ht
    exact ht.trans_eq (mul_comm _ _)
  · refine (mul_le_mul_of_nonneg_left hk (sqrt_nonneg _)).trans ?_
    rw [emb_len _ (by positivity)]
    exact mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)

def Hmat (d : ℕ) (t : ℝ) := energyMatrix (graph d) (energy d) t

def resol (d : ℕ) (t : ℝ) (w : Sites (Size d)) :=
  Hmat d t + diagV w + ((delta d:ℂ)*Complex.I) • (1 : ComplexMatrix (Size d))

def value (d : ℕ) (t : ℝ) (w : Sites (Size d)) :=
  scale d * √|√2 * ((resol d t w)⁻¹ (origin d) (origin d)).im|

def value0 (d : ℕ) (w : Sites (Size d)) := √(size (Fiber d))*len (limZ w)

lemma scale_nn (d : ℕ) : 0 ≤ scale d := sqrt_nonneg _

lemma A_eq (d : ℕ) (t : ℝ) :
    A d t = ∫ w, value d t w ∂lawVec (Fin (Size d)) := by
  rw [A,andersonMoment]
  simp only [← Real.sqrt_eq_rpow]
  rw [← integral_const_mul]
  rfl

lemma entry_meas (H : ComplexMatrix n) (s a : ℝ) (o : Fin n) :
    Measurable (fun w : Sites n => a * √|√2 *
      ((H + diagV w + ((s:ℂ)*Complex.I) • (1 : ComplexMatrix n))⁻¹ o o).im|) := by
  let M := fun w : Sites n => H + diagV w + ((s:ℂ)*Complex.I) • (1 : ComplexMatrix n)
  have h : Continuous M := by unfold M diagV; fun_prop
  have hm : Measurable (fun w => (M w)⁻¹ o o) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
    exact h.matrix_det.measurable.inv.mul (h.matrix_adjugate.matrix_elem o o).measurable
  exact measurable_const.mul (measurable_const.mul
    (Complex.continuous_im.measurable.comp hm)).abs.sqrt

lemma value_meas (d : ℕ) (t : ℝ) : Measurable (value d t) :=
  entry_meas (Hmat d t) (delta d) (scale d) (origin d)

lemma value_bound (d : ℕ) (t : ℝ) (w : Sites (Size d)) :
    ‖value d t w‖ ≤ scale d * √(√2 * (1/delta d)) := by
  let o := origin d
  let G := (resol d t w)⁻¹
  have hd := delta_pos d
  have he : -(G o o).im = delta d * ∑ j, ‖G o j‖ ^ 2 :=
    ward_identity_im (energyMatrix_isSymm _ _ _) (energyMatrix_isHermitian _ _ _) w hd o
  have ht : |(G o o).im|^2 ≤ ∑ j, ‖G o j‖ ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _).trans
      (Finset.single_le_sum (f:=fun j => ‖G o j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ o))
  have hl : |(G o o).im| ≤ 1/delta d := by
    rw [le_div_iff₀ hd]
    rcases (abs_nonneg (G o o).im).eq_or_lt with hx|hx
    · rw [← hx,zero_mul]; exact zero_le_one
    apply le_of_mul_le_mul_left _ hx
    linarith only [mul_le_mul_of_nonneg_left ht hd.le,he,neg_le_abs (G o o).im]
  have hp := scale_nn d
  rw [value,Real.norm_of_nonneg (by positivity),abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hl (sqrt_nonneg _))) hp

lemma value_lim {d : ℕ} (hd : Odd d) (w : Sites (Size d)) :
    Tendsto (fun t => value d t w) (𝓝[>] 0) (𝓝 (value0 d w)) := by
  have h := (core_cut hd).lim w (delta_pos d)
  have e (t : ℝ) : (t:ℂ)⁻¹ • core d + sh w (delta d) = resol d t w := by
    rw [sh,← add_assoc]
    rfl
  simp_rw [e] at h
  have hi := tendsto_matrix.mp h (origin d) (origin d)
  have himt := (Complex.continuous_im.tendsto _).comp hi
  have ht := ((himt.const_mul (√2)).abs.sqrt).const_mul (scale d)
  have him : -(limitG (core d) (projC d) (sh w (delta d)) (origin d) (origin d)).im =
      delta d * len (limZ w)^2 := col_im (core_cut hd) w (delta_pos d) (origin d)
  have hv : |√2 * (limitG (core d) (projC d) (sh w (delta d)) (origin d) (origin d)).im| =
      pin d * len (limZ w)^2 := by
    have hp := pin_pos d
    rw [← abs_neg,← mul_neg,him,delta,← mul_assoc,mul_div_cancel₀ _ (by positivity),
      abs_of_nonneg (by positivity)]
  rw [hv] at ht
  have eq : scale d * √(pin d * len (limZ w)^2) = value0 d w := by
    have hp := pin_pos d
    rw [scale,Real.sqrt_mul hp.le,Real.sqrt_sq (len_nn _),← mul_assoc,
      ← Real.sqrt_mul (by positivity),div_mul_cancel₀ _ hp.ne', value0,size,card_fiber]
    push_cast
    <;> rfl
  rw [eq] at ht
  exact ht

lemma A_lim {d : ℕ} (hd : Odd d) : Tendsto (A d) (𝓝[>] 0)
    (𝓝 (∫ w, value0 d w ∂lawVec (Fin (Size d)))) := by
  rw [show A d = fun t => ∫ w, value d t w ∂lawVec (Fin (Size d)) from funext (A_eq d)]
  exact tendsto_integral_filter_of_dominated_convergence
    (fun _ => scale d * √(√2 * (1/delta d)))
    (Eventually.of_forall fun t => (value_meas d t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun w => value_bound d t w)
    (integrable_const _) (ae_of_all _ fun w => value_lim hd w)

lemma int_bound {d : ℕ} (hd : Odd d) :
    (∫ w, value0 d w ∂lawVec (Fin (Size d))) ≤ √2 * budget d (2^d) := by
  let ν := lawVec (Fin (Size d))
  let e := rearr (index d)
  let T := tree (Fiber d) d
  have he := rearr_mp (index d)
  have hn : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
  have hb : 0 ≤ budget d (2^d) := by
    have := termK_nn hn d
    unfold budget
    positivity
  by_cases hi : Integrable (value0 d) ν
  swap
  · rw [integral_undef hi]; positivity
  have hnn : 0 ≤ᵐ[ν] value0 d := ae_of_all _ (fun w => mul_nonneg (sqrt_nonneg _) (len_nn _))
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ √2 * budget d (2^d)),
    ofReal_integral_eq_lintegral_ofReal hi hnn,ENNReal.ofReal_mul (sqrt_nonneg _)]
  have hc := ((tree_law (card_fiber d) d).2.pull he) ((2:ℝ)^d) hn
  refine le_trans ?_ (mul_le_mul_right hc _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [he.quasiMeasurePreserving.ae (tree_sol (card_fiber d) d)] with w hw
  have h' := ENNReal.ofReal_le_ofReal (projected_bound hd w hw)
  rw [ENNReal.ofReal_mul (sqrt_nonneg (2:ℝ))] at h'
  exact h'

lemma budget_est {d : ℕ} (hd : 1 ≤ d) :
    √2 * budget d (2^d) < 200000*(d:ℝ)^2*1.240^d := by
  have hn : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hr : 1 ≤ (1.24:ℝ)^d := one_le_pow₀ (by norm_num)
  have hl : log (2:ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have ht : termK d (2^d) ≤ 40004*(d:ℝ)*1.24^d := by
    unfold termK
    rw [Real.log_pow]
    have h := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (d:ℝ)*1.24^d)
    have h' := one_le_mul_of_one_le_of_one_le hn hr
    linarith only [h,h']
  have h0 := termK_nn (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=d)) d
  have hh : √(2:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold budget
  refine lt_of_le_of_lt (mul_le_mul hh
    (mul_le_mul (by linarith : (d:ℝ)+1 ≤ 2*d) ht h0 (by positivity)) (by positivity) (by norm_num)) ?_
  linarith only [show 0 < (d:ℝ)^2*1.24^d by positivity]

theorem upper_rate :
    ∃ C : ℝ, ∀ᶠ d : ℕ in atTop, Odd d → ∀ᶠ t : ℝ in 𝓝[>] 0,
      A d t ≤ C * (d:ℝ)^2 * (1.240:ℝ)^d := by
  refine ⟨200000,?_⟩
  filter_upwards [eventually_ge_atTop 1] with d hd
  intro ho
  exact ((A_lim ho).eventually (gt_mem_nhds ((int_bound ho).trans_lt (budget_est hd)))).mono
    fun _ h => le_of_lt h

end Anderson
end Hierarchy
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_27863.main) :=
  Hierarchy.disproof_of_rates Hierarchy.Anderson.upper_rate Hierarchy.lower_rate
