import OMAStatements.S_oeis_a375204
import Mathlib

/-!
# Record values for the smallest coordinate in three squares

The record propagation and finite initial values below are from @Air-crypto's
merged reduction `oeis-a375204.R2`. We reuse that argument to turn the
new short-coordinate estimates into two narrower hypotheses on the original
statement. A denominator-three reflection and a denominator-five rotation
preserve the sum of squares and yield smaller coordinates. For multiples of
nine or twenty-five, a preliminary transformation supplies a representation
with every coordinate divisible by three or five.
-/
namespace OMA.R_oeis_a375204_R3

open OMA.S_oeis_a375204

private def Rep (n x : ℕ) : Prop := ∃ y z : ℤ, (n : ℤ) = (x : ℤ)^2 + y^2 + z^2

private noncomputable def h (n : ℕ) : ℕ := (a n).toNat

private theorem h_rep {n : ℕ} (ex : ∃ x, Rep n x) :
    Rep n (h n) ∧ ∀ x, Rep n x → h n ≤ x := by
  classical
  have ha : a n = (Nat.find ex : ℕ) := by
    unfold a
    simp [Rep] at ex ⊢
    split <;> rename_i hh
    · rfl
    · exact (hh ex).elim
  simp only [h, ha, Int.toNat_natCast]
  exact ⟨Nat.find_spec ex, fun _ hx => Nat.find_min' ex hx⟩

private theorem h_zero {n : ℕ} (no : ¬ ∃ x, Rep n x) : h n = 0 := by
  classical
  have hno : ¬ ∃ x : ℕ, ∃ y z : ℤ, (n:ℤ) = (x:ℤ)^2+y^2+z^2 := no
  simp [h, a, hno]

private theorem even_coords {x y z : ℤ} (hm : (x^2 + y^2 + z^2)%4 = 0) :
    x%2 = 0 ∧ y%2 = 0 ∧ z%2 = 0 := by
  have sq (v : ℤ) : v^2 % 4 = v%2 := by
    have h : v%4 < 4 := Int.emod_lt_of_pos _ (by decide)
    have h' : 0 ≤ v%4 := Int.emod_nonneg _ (by decide)
    rw [pow_two, Int.mul_emod]
    have e : v%4%2 = v%2 := Int.emod_emod_of_dvd _ (by decide)
    rw [←e]
    interval_cases v%4 <;> decide
  rw [Int.add_emod, Int.add_emod (x^2), sq, sq, sq] at hm
  omega

private theorem rep_four {n x : ℕ} :
    Rep (4*n) x ↔ 2 ∣ x ∧ Rep n (x/2) := by
  constructor
  · rintro ⟨y,z,he⟩
    push_cast at he
    obtain ⟨hx, hy, hz⟩ := even_coords (x := (x:ℤ)) (y := y) (z := z) (by rw [← he]; omega)
    have hh : ((x/2:ℕ):ℤ)*2 = x := by omega
    have h1 : y/2*2 = y := by omega
    have h2 : z/2*2 = z := by omega
    refine ⟨by omega, y/2, z/2, ?_⟩
    rw [←hh, ←h1, ←h2] at he
    nlinarith
  · rintro ⟨hd,y,z,he⟩
    have hh : ((x/2:ℕ):ℤ)*2 = x := by omega
    refine ⟨2*y,2*z,?_⟩
    push_cast
    rw [←hh]
    nlinarith

private theorem h_four (n : ℕ) : h (4*n) = 2*h n := by
  by_cases ex : ∃ x, Rep n x
  · obtain ⟨hr,hl⟩ := h_rep ex
    have lift : Rep (4*n) (2*h n) := rep_four.mpr ⟨by simp, by simpa using hr⟩
    obtain ⟨hr',hl'⟩ := h_rep ⟨_,lift⟩
    obtain ⟨he,hq⟩ := rep_four.mp hr'
    have lo := hl _ hq
    have hi := hl' _ lift
    omega
  · rw [h_zero ex, h_zero (n := 4*n) (by rintro ⟨x,hx⟩; exact ex ⟨_,(rep_four.mp hx).2⟩)]


/- Each five-bit field gives the least coordinate or the sentinel 31. The other two tables supply witnesses. The bounded universal checks prove their minimality. -/
private def tab (n : ℕ) : ℕ := (153059028728123255457496800989021191645570876388490143999067460782588085117533729085013700283069649356451509628923503443135274908541825277567355910583956358225666572483946770222173835997428991562808830181615066290208609487432398847208628408524385967660182899425623187518426872632695432863668438422424398314072906565073922257025310950883542083784773536800507240104334680031564392329751427744764600610314168472945926399554824278180349142086314706052290129748494325902822730420335518825023144439699111543734771498714675213575734958069421038409990717314526083825668757701241388209810761182392156579090184158416639184412373142041050408821470398180396420189888193470000247929861931607835405915037899488664088857286111139933659318876761173448697630036650028180032084116164770267052793482470721651827582498264107416803587644058109135857986745721632560904103956122418441938633381707046404295694420119799533255179900724798833964682740761813200055450770745010458966625607417820899361701599079500408290454250460956674578010522464843663500809327055438831394047378990501850894358088698597723163496191070513808444624881205007998752016981904202723298636379301018053795414016 >>> (5*n)) % 32
private def yt (n : ℕ) : ℕ := (144366796443830211056342439419388702561241008698376996628429092320909795337212882304217423112306753823027428178410461997952567564049031738082249142300661196415852970617684254109992437051430704387843647974289716107424552083041537896068331529343402425731203683492681030396104235898227191022793534286769392201369498496926575609549323605758174872915787525676547692007442684445931793427781766269472798129735532887016552258508141489489271354040172746078770072961598075634738312563624403463941749939054001947095397073868961983432293962596213199677909134392345295099504488885208709593093869357086665752037560231077123290952198657458434342132767481438948227429702425649712801773240772962533092667565432756187598193502126695362648788008006302046079736433340372151772440360384966595213750752186819217732231753843104742336700322234195448672143139073743972763287609394518361398404023784099311410525868086648724427952317465181548359902213119656618477373825280423638759998944779828650189580439785118496955903261791041739852447603238063537061504814189689201150868492293317864758985661352624488019082049079221383633985096938575437610916290467037691698926037838676431411905536 >>> (5*n)) % 32
private def zt (n : ℕ) : ℕ := (144557553289718286570480078792515501826601158354981589723846308843780587148291856582743065304729447640550365006634523182984950770897052894107637665145663420654412149606351911873853631279720872852755514958683668668496699914900938083663969794475787663027916827126816580101964126677668137075664088058248583097403034013415810417527291638965146201688922942837778936621832070578592717015215140974425065156721976731874129107841998901042304477417026250246626755983765641412698076336498086592915455902269158996094506654291334718405673353131787254831960453092986771369699196017540284291477408352525188865673623714450747853879210063543984429301402646934782578708539324827751780471036671728081287759615304426179166344202911907591818927447313164432325427055786594290571751327726636596114717826146111970297726379214306567063197266964500920277969980314004921064435325561695510374585534515480746221248473979361566822359302745826830148282322678513738887311102173267249378050725675627339122400209666378095561049844998156729588830688323908886699675723341904285475172955263689168104402924525397594771205281030514950929206013500790715677239219585476332173702286133950784418645024 >>> (5*n)) % 32

set_option maxRecDepth 5000 in
private theorem cert_wit :
    ∀ n : Fin 769, tab n < 31 → tab n ^ 2 + yt n ^ 2 + zt n ^ 2 = n := by decide

private theorem bound0 : ∀ y z : Fin 28, let n := 0^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 0 := by decide
private theorem bound1 : ∀ y z : Fin 28, let n := 1^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 1 := by decide
private theorem bound2 : ∀ y z : Fin 28, let n := 2^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 2 := by decide
private theorem bound3 : ∀ y z : Fin 28, let n := 3^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 3 := by decide
private theorem bound4 : ∀ y z : Fin 28, let n := 4^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 4 := by decide
private theorem bound5 : ∀ y z : Fin 28, let n := 5^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 5 := by decide
private theorem bound6 : ∀ y z : Fin 28, let n := 6^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 6 := by decide
private theorem bound7 : ∀ y z : Fin 28, let n := 7^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 7 := by decide
private theorem bound8 : ∀ y z : Fin 28, let n := 8^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 8 := by decide
private theorem bound9 : ∀ y z : Fin 28, let n := 9^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 9 := by decide
private theorem bound10 : ∀ y z : Fin 28, let n := 10^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 10 := by decide
private theorem bound11 : ∀ y z : Fin 28, let n := 11^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 11 := by decide
private theorem bound12 : ∀ y z : Fin 28, let n := 12^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 12 := by decide
private theorem bound13 : ∀ y z : Fin 28, let n := 13^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 13 := by decide
private theorem bound14 : ∀ y z : Fin 28, let n := 14^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 14 := by decide
private theorem bound15 : ∀ y z : Fin 28, let n := 15^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 15 := by decide
private theorem bound16 : ∀ y z : Fin 28, let n := 16^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 16 := by decide
private theorem bound17 : ∀ y z : Fin 28, let n := 17^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 17 := by decide
private theorem bound18 : ∀ y z : Fin 28, let n := 18^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 18 := by decide
private theorem bound19 : ∀ y z : Fin 28, let n := 19^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 19 := by decide
private theorem bound20 : ∀ y z : Fin 28, let n := 20^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 20 := by decide
private theorem bound21 : ∀ y z : Fin 28, let n := 21^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 21 := by decide
private theorem bound22 : ∀ y z : Fin 28, let n := 22^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 22 := by decide
private theorem bound23 : ∀ y z : Fin 28, let n := 23^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 23 := by decide
private theorem bound24 : ∀ y z : Fin 28, let n := 24^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 24 := by decide
private theorem bound25 : ∀ y z : Fin 28, let n := 25^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 25 := by decide
private theorem bound26 : ∀ y z : Fin 28, let n := 26^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 26 := by decide
private theorem bound27 : ∀ y z : Fin 28, let n := 27^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ 27 := by decide
private theorem cert_min : ∀ x y z : Fin 28, let n := x.val^2+y.val^2+z.val^2
    n ≤ 768 → tab n ≤ x := by
  intro x
  fin_cases x
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound15
  · exact bound16
  · exact bound17
  · exact bound18
  · exact bound19
  · exact bound20
  · exact bound21
  · exact bound22
  · exact bound23
  · exact bound24
  · exact bound25
  · exact bound26
  · exact bound27
private def ht (n : ℕ) : ℕ := if tab n < 31 then tab n else 0

private theorem h_tab {n : ℕ} (hn : n ≤ 768) : h n = ht n := by
  have lower (x : ℕ) (hx : Rep n x) : tab n ≤ x ∧ x < 28 := by
    obtain ⟨y,z,ha⟩ := hx
    have eq : n = x^2 + y.natAbs^2 + z.natAbs^2 := by
      zify
      simpa [sq_abs] using ha
    have small (a : ℕ) (h : a^2 ≤ n) : a < 28 := by
      by_contra! h'
      nlinarith [Nat.pow_le_pow_left h' 2]
    have bx := small x (by omega)
    have byy := small y.natAbs (by omega)
    have bz := small z.natAbs (by omega)
    refine ⟨?_, bx⟩
    have hh := cert_min ⟨x,bx⟩ ⟨y.natAbs,byy⟩ ⟨z.natAbs,bz⟩
    simpa [← eq] using hh (by simpa [← eq] using hn)
  by_cases ex : ∃ x, Rep n x
  · obtain ⟨hrep,hmin⟩ := h_rep ex
    obtain ⟨le,lt⟩ := lower _ hrep
    have small : tab n < 31 := by omega
    have cert := cert_wit ⟨n,by omega⟩ small
    change tab n ^ 2 + yt n ^ 2 + zt n ^ 2 = n at cert
    have hle := hmin (tab n) ⟨yt n,zt n,by exact_mod_cast cert.symm⟩
    simpa [ht,small] using Nat.le_antisymm hle le
  · rw [h_zero ex]
    unfold ht
    split <;> rename_i hh
    · have cert : tab n ^ 2 + yt n ^ 2 + zt n ^ 2 = n := cert_wit ⟨n,by omega⟩ hh
      exact (ex ⟨tab n,yt n,zt n,by exact_mod_cast cert.symm⟩).elim
    · rfl

private def Peak (n : ℕ) : Prop := ∀ j, j < n → h j < h n

private theorem pow_height (k : ℕ) : h (3*4^k) = 2^k := by
  induction k with
  | zero => rw [show 3*4^0 = 3 by decide, h_tab (by decide : 3 ≤ 768)]; decide
  | succ k ih => rw [pow_succ, show 3*(4^k*4) = 4*(3*4^k) by ring, h_four, ih, pow_succ]; ring

private theorem geom (n : ℕ) : 3*(h n)^2 ≤ n := by
  by_cases ex : ∃ x, Rep n x
  · obtain ⟨⟨y,z,ha⟩, hm⟩ := h_rep ex
    have h1 := hm y.natAbs ⟨h n,z,by push_cast; simpa [sq_abs,add_comm,add_left_comm,add_assoc] using ha⟩
    have h2 := hm z.natAbs ⟨h n,y,by push_cast; simpa [sq_abs,add_comm,add_left_comm,add_assoc] using ha⟩
    have : n = (h n)^2 + y.natAbs^2 + z.natAbs^2 := by
      zify
      simpa [sq_abs] using ha
    nlinarith [Nat.pow_le_pow_left h1 2, Nat.pow_le_pow_left h2 2]
  · simp [h_zero ex]

private theorem powers_peak (k : ℕ) : Peak (3*4^k) := by
  intro j hj
  rw [pow_height]
  have hi := geom j
  by_contra! he
  have hq := Nat.pow_le_pow_left he 2
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul] at hq
  norm_num at hq
  omega

private def Ladder : Prop := ∀ n : ℕ, 753 < n → ¬ 4 ∣ n → 6 * (a n).toNat ^ 2 ≤ n

private def Exclusion : Prop := ∀ n p : ℕ, 753 < n → ¬ 4 ∣ n → p.Prime → 5 < p → p ∣ (a n).toNat →
    12 * (a n).toNat ^ 2 ≤ n

set_option maxRecDepth 5000 in
private theorem small_primitive :
    ∀ n : Fin 754, ¬4∣n.val → ht n ≤ 9 := by decide

private theorem double_peak (H : Ladder) {m : ℕ} (hm : Peak m) (hv : 5 ≤ h m)
    (hr : m ≤ 6*(h m)^2) : Peak (4*m) := by
  intro j hj
  rw [h_four]
  by_cases hd : 4∣j
  · obtain ⟨i,rfl⟩ := hd
    rw [h_four]
    have := hm i (by omega)
    omega
  · by_cases hl : j ≤ 753
    · have := small_primitive ⟨j,by omega⟩ hd
      rw [h_tab (by omega : j ≤ 768)]
      change ht j ≤ 9 at this
      omega
    · have hb : 6*(h j)^2 ≤ j := H j (by omega) hd
      by_contra! hc
      nlinarith [Nat.pow_le_pow_left hc 2]

private theorem seed {n : ℕ} (hn : n ≤ 768)
    (check : ∀ j : Fin n, ht j < ht n) : Peak n := by
  intro j hj
  rw [h_tab (by omega : j ≤ 768), h_tab hn]
  exact check ⟨j,hj⟩

private theorem scale (k m : ℕ) : h (4^k*m) = 2^k*h m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 4^k*4*m = 4*(4^k*m) by ring, h_four, ih, pow_succ]; ring

private theorem scale_peak (H : Ladder) {m : ℕ} (hm : Peak m) (hv : 5 ≤ h m)
    (hr : m ≤ 6*(h m)^2) (k : ℕ) : Peak (4^k*m) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ, show 4^k*4*m = 4*(4^k*m) by ring]
    apply double_peak H ih
    · rw [scale]; exact hv.trans (Nat.le_mul_of_pos_left _ (by positivity))
    · rw [scale, mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
      change 4^k*m ≤ 6*(4^k*(h m)^2)
      nlinarith [Nat.mul_le_mul_left (4^k) hr]

private theorem record_of_peak {m : ℕ} (hv : 0 < h m) (hm : Peak m) :
    IsRecord ((h m : ℕ) : ℤ) := by
  refine ⟨m, ?_, fun j hj => ?_⟩
  · unfold h at hv ⊢
    omega
  · have hh := hm j hj
    unfold h at hh hv ⊢
    omega

private theorem band {n : ℕ} (hn : 3 ≤ n) : ∃ k : ℕ, 3*4^k ≤ n ∧ n < 12*4^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 12
    · exact ⟨0,by simpa,by simpa⟩
    obtain ⟨k,lo,hi⟩ := ih (n/4) (by omega) (by omega)
    refine ⟨k+1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

set_option maxRecDepth 5000 in
private theorem small_factors : ∀ n : Fin 754, ¬4∣n.val →
    ht n ∈ ([0,1,2,3,4,5,6,8,9] : List ℕ) ∨ (427<n.val ∧ ht n ≤ 9) := by decide

private theorem smooth_peak (H : Exclusion) (m : ℕ) (hm : Peak m) (hv : 0 < h m)
    (p : ℕ) (hp : p.Prime) (hd : p∣h m) : p=2 ∨ p=3 ∨ p=5 := by
  by_cases small : p ≤ 5
  · interval_cases p <;> norm_num at *
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have h0 : 0 < m := by
      by_contra! hz
      have h := h_tab (by decide : 0≤768)
      have : ht 0=0 := by decide
      have : m=0 := by omega
      subst m
      omega
    by_cases hf : 4∣m
    · obtain ⟨i,rfl⟩ := hf
      rw [h_four] at hd hv
      rcases hp.dvd_mul.mp hd with h2 | hi
      · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
      · apply ih i (by omega) _ (by omega) hi
        intro j hj
        have hb := hm (4*j) (by omega)
        rw [h_four,h_four] at hb
        omega
    by_cases hs : m ≤ 753
    · have he := h_tab (by omega : m≤768)
      rcases small_factors ⟨m,by omega⟩ hf with hlist | hearly
      · change ht m ∈ _ at hlist
        rw [←he] at hlist
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hlist
        have hp2 := hp.two_le
        rcases hlist with e|e|e|e|e|e|e|e|e <;> rw [e] at hd hv <;> first
        | omega
        | (have hle := Nat.le_of_dvd (by decide) hd; interval_cases p <;> norm_num at *)
      · obtain ⟨hlt,hle⟩ := hearly
        have high : h 427 = 9 := (h_tab (by decide)).trans (by decide)
        have hh := hm 427 hlt
        change ht m ≤ 9 at hle
        omega
    · have hb : 12*(h m)^2 ≤ m := H m p (by omega) hf hp (by omega) hd
      obtain ⟨k,lo,hi⟩ := band (n:=m) (by omega)
      have eq : (2^k)^2 = 4^k := by rw [←pow_mul,Nat.mul_comm k 2,pow_mul]; norm_num
      have lt : 3*4^k < m := by
        by_contra! h'
        have he : m=3*4^k := by omega
        rw [he,pow_height,eq] at hb
        omega
      have hh := hm _ lt
      rw [pow_height] at hh
      nlinarith [Nat.pow_le_pow_left hh.le 2]

private def Barrier (n h : ℤ) : Prop :=
  ∀ x y z : ℤ, x^2+y^2+z^2=n → h ≤ |x|

private theorem triple_bounds {n h x y z : ℤ} (bar : Barrier n h)
    (e : x^2+y^2+z^2=n) (sx : 0 ≤ x) (sy : 0 ≤ y) (sz : 0 ≤ z)
    (pos : 0 < h) (near : n < 6*h^2) :
    (h ≤ x ∧ x < 2*h) ∧ (h ≤ y ∧ y < 2*h) ∧ (h ≤ z ∧ z < 2*h) := by
  have lx := bar x y z e
  have ly := bar y z x (by linarith only [e])
  have lz := bar z x y (by linarith only [e])
  rw [abs_of_nonneg sx] at lx
  rw [abs_of_nonneg sy] at ly
  rw [abs_of_nonneg sz] at lz
  have sqx := pow_le_pow_left₀ pos.le lx 2
  have sqy := pow_le_pow_left₀ pos.le ly 2
  have sqz := pow_le_pow_left₀ pos.le lz 2
  refine ⟨⟨lx,?_⟩,⟨ly,?_⟩,lz,?_⟩ <;> by_contra! huge <;>
    nlinarith [pow_le_pow_left₀ (show 0 ≤ 2*h by omega) huge 2]

private theorem reflect_three {n h x y z : ℤ} (bar : Barrier n h)
    (e : x^2+y^2+z^2=n) (bx : h≤x ∧ x<2*h) (by' : h≤y ∧ y<2*h)
    (bz : h≤z ∧ z<2*h) (dv : 3 ∣ x+y-z) : False := by
  obtain ⟨q,hq⟩ := dv
  let d := 2*q
  have hd : 3*d=2*(x+y-z) := by dsimp [d]; omega
  have eq : (x-d)^2+(y-d)^2+(-z-d)^2=x^2+y^2+z^2 := by linear_combination d*hd
  by_cases hxy : x≤y
  · have hh := bar (x-d) (y-d) (-z-d) (eq.trans e)
    have lt : |x-d| < h := abs_lt.mpr ⟨by omega,by omega⟩
    omega
  · have hh := bar (y-d) (x-d) (-z-d) (by linarith only [eq,e])
    have lt : |y-d| < h := abs_lt.mpr ⟨by omega,by omega⟩
    omega

private def turns (x y : ℤ) : Prop := 5 ∣ 3*x-4*y ∧ 5 ∣ 4*x+3*y

private theorem rotate_five {n h x y z : ℤ} (bar : Barrier n h) (e : x^2+y^2+z^2=n)
    (bx : h≤x ∧ x<2*h) (by' : h≤y ∧ y<2*h) (dv : turns x y) : False := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := dv
  have sum : (5*u)^2+(5*v)^2=25*(x^2+y^2) := by rw [← hu,← hv];ring
  have hh := bar u v z (by nlinarith only [sum,e])
  have lt : |u|<h := abs_lt.mpr ⟨by omega,by omega⟩
  omega

private theorem three_mod (x y z : ℤ) (hm : ((x^2+y^2+z^2 : ℤ) : ZMod 3)=2) :
    3 ∣ x+y-z ∨ 3 ∣ y+z-x ∨ 3 ∣ z+x-y := by
  have cert : ∀ a b c : ZMod 3, a^2+b^2+c^2=2 →
      a+b-c=0 ∨ b+c-a=0 ∨ c+a-b=0 := by decide +kernel
  push_cast at hm
  have h := cert x y z hm
  have dv (v : ℤ) : (3:ℤ) ∣ v ↔ (v:ZMod 3)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v 3).symm
  simpa only [dv, Int.cast_sub,Int.cast_add] using h

private theorem five_mod (x y z : ℤ) (hm : ((x^2+y^2+z^2 : ℤ) : ZMod 5) ≠ 2 ∧
    ((x^2+y^2+z^2 : ℤ) : ZMod 5) ≠ 3) :
    turns x y ∨ turns y x ∨ turns x z ∨ turns z x ∨ turns y z ∨ turns z y := by
  let T := fun a b : ZMod 5 => 3*a-4*b=0 ∧ 4*a+3*b=0
  have cert : ∀ a b c : ZMod 5, (a^2+b^2+c^2≠2 ∧ a^2+b^2+c^2≠3) →
      T a b ∨ T b a ∨ T a c ∨ T c a ∨ T b c ∨ T c b := by decide +kernel
  push_cast at hm
  have h := cert x y z hm
  have dv (v : ℤ) : (5:ℤ) ∣ v ↔ (v:ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).symm
  simpa only [turns, dv, Int.cast_sub, Int.cast_add,
    Int.cast_mul,Int.cast_ofNat,T] using h


private def scaled (q n : ℤ) : Prop :=
  ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ q ∣ x ∧ q ∣ y ∧ q ∣ z

private theorem scaled_sorted {q n : ℤ} (has : scaled q n) :
    ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ q ∣ x ∧ q ∣ y ∧ q ∣ z ∧ 0≤x ∧ x≤y ∧ y≤z := by
  obtain ⟨a,b,c,eq,da,db,dc⟩ := has
  have build (u v w : ℤ) (hu : q∣u) (hv : q∣v) (hw : q∣w)
      (e : u^2+v^2+w^2=n) (s : |u|≤|v|) (t : |v|≤|w|) :
      ∃ x y z : ℤ, x^2+y^2+z^2=n ∧ q∣x ∧ q∣y ∧ q∣z ∧ 0≤x ∧ x≤y ∧ y≤z :=
    ⟨|u|,|v|,|w|,by simpa only [sq_abs] using e,by simpa using hu,by simpa using hv,by simpa using hw,abs_nonneg _,s,t⟩
  rcases le_total |a| |b| with ab|ba
  · rcases le_total |b| |c| with bc|cb
    · exact build _ _ _ da db dc eq ab bc
    · rcases le_total |a| |c| with ac|ca
      · exact build _ _ _ da dc db (by linarith only [eq]) ac cb
      · exact build _ _ _ dc da db (by linarith only [eq]) ca ab
  · rcases le_total |a| |c| with ac|ca
    · exact build _ _ _ db da dc (by linarith only [eq]) ba ac
    · rcases le_total |b| |c| with bc|cb
      · exact build _ _ _ db dc da (by linarith only [eq]) bc ca
      · exact build _ _ _ dc db da (by linarith only [eq]) cb ba

private theorem barrier_three (n h x y z : ℤ) (bar : Barrier n h)
    (eq : x^2+y^2+z^2=n) (dv : 3∣x+y+z) : 3*h ≤ |x-2*y-2*z| := by
  obtain ⟨k,hk⟩ := dv
  have e : (x-2*k)^2+(y-2*k)^2+(z-2*k)^2=x^2+y^2+z^2 := by linear_combination (-4*k)*hk
  have b := bar _ _ _ (e.trans eq)
  have id : x-2*y-2*z=3*(x-2*k) := by omega
  rw [id,abs_mul]
  norm_num
  omega

private theorem square_barriers {n h x y z : ℤ} (bar : Barrier n h) (eq : x^2+y^2+z^2=n)
    (hx : 0≤x) (xy : x≤y) (yz : y≤z) (ph : 0<h) (near : n<12*h^2) :
    h≤x ∧ x<2*h ∧ z<4*h ∧ (3*h≤z → 2*(x+y)<5*h) := by
  have b := bar _ _ _ eq
  rw [abs_of_nonneg hx] at b
  have sy := pow_le_pow_left₀ hx xy 2
  have sz := pow_le_pow_left₀ hx (xy.trans yz) 2
  refine ⟨b,?_,?_,?_⟩
  · by_contra! bad
    nlinarith [pow_le_pow_left₀ (show 0≤2*h by omega) bad 2]
  · by_contra! bad
    nlinarith [pow_le_pow_left₀ (show 0≤4*h by omega) bad 2,sq_nonneg x,sq_nonneg y]
  · intro bad
    by_contra! far
    have h1 := pow_le_pow_left₀ (show 0≤3*h by omega) bad 2
    have h2 := pow_le_pow_left₀ (show 0≤5*h by omega) far 2
    nlinarith [sq_nonneg (x-y),sq_nonneg h]

private theorem strong_three {n h : ℤ} (bar : Barrier n h) (ph : 0<h) (has : scaled 3 n) :
    12*h^2≤n := by
  by_contra! near
  obtain ⟨x,y,z,eq,dx,dy,dz,hx,xy,yz⟩ := scaled_sorted has
  obtain ⟨low,xhi,zhi,large⟩ := square_barriers bar eq hx xy yz ph near
  by_cases lower : z<3*h
  · have b := barrier_three n h x z (-y) bar (by linarith only [eq])
      (dvd_add (dvd_add dx dz) (dvd_neg.mpr dy))
    have lt : |x-2*z-2*(-y)|<3*h := abs_lt.mpr ⟨by omega,by omega⟩
    omega
  · have b := barrier_three n h z x y bar (by linarith only [eq])
      (dvd_add (dvd_add dz dx) dy)
    have := large (by omega)
    have lt : |z-2*x-2*y|<3*h := abs_lt.mpr ⟨by omega,by omega⟩
    omega

private theorem strong_five {n h : ℤ} (bar : Barrier n h) (ph : 0<h) (has : scaled 5 n) :
    12*h^2≤n := by
  by_contra! near
  obtain ⟨x,y,z,eq,dx,dy,dz,hx,xy,yz⟩ := scaled_sorted has
  obtain ⟨low,xhi,_,_⟩ := square_barriers bar eq hx xy yz ph near
  have yhi : 2*y<5*h := by
    by_contra! bad
    nlinarith [pow_le_pow_left₀ (show 0≤5*h by omega) bad 2,
      pow_le_pow_left₀ (show 0≤y by omega) yz 2,sq_nonneg x]
  obtain ⟨a,rfl⟩ := dx
  obtain ⟨b,rfl⟩ := dy
  have e : (4*a-3*b)^2+(3*a+4*b)^2+z^2=n := by nlinarith only [eq]
  have lb := bar _ _ _ e
  have lt : |4*a-3*b|<h := abs_lt.mpr ⟨by omega,by omega⟩
  omega


private def lift3 (a b c : ℤ) : Prop :=
  9∣3*a-2*(a+b+c) ∧ 9∣3*b-2*(a+b+c) ∧ 9∣3*c-2*(a+b+c)

private theorem from_lift3 {n a b c : ℤ} (eq : a^2+b^2+c^2=n) (good : lift3 a b c) :
    scaled 3 n := by
  obtain ⟨ha,hb,hc⟩ := good
  let d := (a+b+c)/3
  have eqd : 3*d=a+b+c := by dsimp [d];omega
  refine ⟨a-2*d,b-2*d,c-2*d,?_,by omega,by omega,by omega⟩
  calc
    _ = a^2+b^2+c^2 := by linear_combination 4*d*eqd
    _ = n := eq

private theorem scale_three {n x y z : ℤ} (eq : x^2+y^2+z^2=n) (dv : 9∣n) :
    scaled 3 n := by
  let T := fun a b c : ZMod 9 => 3*a-2*(a+b+c)=0 ∧ 3*b-2*(a+b+c)=0 ∧ 3*c-2*(a+b+c)=0
  have cert : ∀ a b c : ZMod 9, a^2+b^2+c^2=0 →
      (3*a=0 ∧ 3*b=0 ∧ 3*c=0) ∨ T a b c ∨ T a b (-c) ∨ T a (-b) c ∨ T a (-b) (-c) := by decide +kernel
  have d9 (v : ℤ) : (9:ℤ)∣v ↔ (v : ZMod 9)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v 9).symm
  have d3 (v : ℤ) : (3:ℤ)∣v ↔ (3:ZMod 9)*(v:ZMod 9)=0 := by
    rw [← Int.cast_ofNat (R:=ZMod 9) (n:=3),← Int.cast_mul, ← d9]
    change (3:ℤ) ∣ v ↔ 9 ∣ 3*v
    omega
  have ze := (d9 _).mp (eq.symm ▸ dv)
  push_cast at ze
  have result : (3∣x ∧ 3∣y ∧ 3∣z) ∨ lift3 x y z ∨ lift3 x y (-z) ∨ lift3 x (-y) z ∨ lift3 x (-y) (-z) := by
    simpa only [d3,lift3,d9,Int.cast_sub,Int.cast_mul,Int.cast_add,Int.cast_neg,Int.cast_ofNat,T] using cert x y z ze
  rcases result with h|h|h|h|h
  · exact ⟨x,y,z,eq,h⟩
  all_goals exact from_lift3 (by simpa only [neg_sq] using eq) h

private theorem scale_five_pair {n x y z : ℤ} (eq : x^2+y^2+z^2=n)
    (dz : 5∣z) (dv : 25∣n) : scaled 5 n := by
  have d25 (v : ℤ) : (25:ℤ)∣v ↔ (v:ZMod 25)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v 25).symm
  have d5 (v : ℤ) : (5:ℤ)∣v ↔ (5:ZMod 25)*(v:ZMod 25)=0 := by
    rw [← Int.cast_ofNat (R:=ZMod 25) (n:=5),← Int.cast_mul,← d25]
    change (5:ℤ) ∣ v ↔ 25 ∣ 5*v
    omega
  have dz2 : 25∣z^2 := by obtain ⟨k,rfl⟩ := dz; exact ⟨k^2,by ring⟩
  have sum : 25∣x^2+y^2 := by omega
  have ze := (d25 _).mp sum
  push_cast at ze
  let T := fun a b : ZMod 25 => 3*a-4*b=0 ∧ 4*a+3*b=0
  have cert : ∀ a b : ZMod 25, a^2+b^2=0 → (5*a=0 ∧ 5*b=0) ∨ T a b ∨ T b a := by decide +kernel
  have cases : (5∣x ∧ 5∣y) ∨ (25∣3*x-4*y ∧ 25∣4*x+3*y) ∨ (25∣3*y-4*x ∧ 25∣4*y+3*x) := by
    simpa only [d5,d25,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_ofNat,T] using cert x y ze
  have build (a b : ℤ) (e : a^2+b^2+z^2=n) (w : 25∣3*a-4*b ∧ 25∣4*a+3*b) : scaled 5 n := by
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := w
    have E : (25*u)^2+(25*v)^2=25*(a^2+b^2) := by rw [←hu,←hv];ring
    exact ⟨5*u,5*v,z,by nlinarith only [E,e],dvd_mul_right _ _,dvd_mul_right _ _,dz⟩
  rcases cases with h|h|h
  · exact ⟨x,y,z,eq,h.1,h.2,dz⟩
  · exact build x y eq h
  · exact build y x (by linarith only [eq]) h

private theorem scale_five {n x y z : ℤ} (eq : x^2+y^2+z^2=n) (dv : 25∣n) :
    scaled 5 n := by
  have d5 (v : ℤ) : (5:ℤ)∣v ↔ (v:ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v 5).symm
  have dn : (5:ℤ)∣x^2+y^2+z^2 := eq.symm ▸ (dvd_trans (by decide : (5:ℤ)∣25) dv)
  have ze := (d5 _).mp dn
  push_cast at ze
  have cert : ∀ a b c : ZMod 5, a^2+b^2+c^2=0 → a=0 ∨ b=0 ∨ c=0 := by decide +kernel
  have cases : 5∣x ∨ 5∣y ∨ 5∣z := by simpa only [d5] using cert x y z ze
  rcases cases with h|h|h
  · exact scale_five_pair (x:=y) (y:=z) (z:=x) (by linarith only [eq]) h dv
  · exact scale_five_pair (x:=x) (y:=z) (z:=y) (by linarith only [eq]) h dv
  · exact scale_five_pair eq h dv

private theorem least_barrier {n : ℕ} (ex : ∃ x, Rep n x) :
    Barrier (n:ℤ) (h n:ℤ) := by
  intro x y z eq
  have rep : Rep n x.natAbs := ⟨y,z,by simpa only [Int.natCast_natAbs,sq_abs] using eq.symm⟩
  have lb := (h_rep ex).2 _ rep
  rw [← Int.natCast_natAbs]
  exact_mod_cast lb

private theorem six_residues (n : ℕ)
    (res : (n:ZMod 3)=2 ∨ ((n:ZMod 5) ≠ 2 ∧ (n:ZMod 5) ≠ 3)) : 6*(h n)^2≤n := by
  by_cases ex : ∃ x, Rep n x
  · obtain ⟨b,c,ec⟩ := (h_rep ex).1
    set x := ((h n : ℕ) : ℤ)
    set y := |b|
    set z := |c|
    have eq : x^2+y^2+z^2=(n:ℤ) := by simpa [x,y,z] using ec.symm
    have bar := least_barrier ex
    by_contra! small
    have near : (n:ℤ)<6*x^2 := by dsimp [x]; exact_mod_cast small
    have ph : 0<x := by apply Int.natCast_pos.mpr; by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at small
    obtain ⟨bx,by',bz⟩ := triple_bounds bar eq ph.le (abs_nonneg _) (abs_nonneg _) ph near
    rcases res with r|r
    · have hm : ((x^2+y^2+z^2:ℤ):ZMod 3)=2 := by rw [eq]; exact_mod_cast r
      rcases three_mod x y z hm with d|d|d
      · exact reflect_three bar eq bx by' bz d
      · exact reflect_three bar (by linarith only [eq]) by' bz bx d
      · exact reflect_three bar (by linarith only [eq]) bz bx by' d
    · have hm : ((x^2+y^2+z^2:ℤ):ZMod 5) ≠ 2 ∧ ((x^2+y^2+z^2:ℤ):ZMod 5) ≠ 3 := by rw [eq]; exact_mod_cast r
      rcases five_mod x y z hm with d|d|d|d|d|d
      · exact rotate_five bar eq bx by' d
      · exact rotate_five (z:=z) bar (by linarith only [eq]) by' bx d
      · exact rotate_five (z:=y) bar (by linarith only [eq]) bx bz d
      · exact rotate_five (z:=y) bar (by linarith only [eq]) bz bx d
      · exact rotate_five (z:=x) bar (by linarith only [eq]) by' bz d
      · exact rotate_five (z:=x) bar (by linarith only [eq]) bz by' d
  · simp [h_zero ex]

private theorem twelve_square (n : ℕ) (dv : 9 ∣ n ∨ 25 ∣ n) : 12*(h n)^2≤n := by
  by_cases ex : ∃ x, Rep n x
  · obtain ⟨b,c,ec⟩ := (h_rep ex).1
    by_cases z : h n=0
    · simp [z]
    have ph : 0 < (h n:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero z
    have bar := least_barrier ex
    rcases dv with d|d
    · have hd : (9:ℤ) ∣ (n:ℤ) := by exact_mod_cast d
      exact_mod_cast strong_three bar ph (scale_three ec.symm hd)
    · have hd : (25:ℤ) ∣ (n:ℤ) := by exact_mod_cast d
      exact_mod_cast strong_five bar ph (scale_five ec.symm hd)
  · simp [h_zero ex]


/-- The coefficient-six bound on the leftover residue classes. -/
def H1 : Prop := ∀ n : ℕ, 753 < n → ¬4 ∣ n → ¬9 ∣ n →
    (n : ZMod 3) ≠ 2 → ((n : ZMod 5) = 2 ∨ (n : ZMod 5) = 3) →
    6 * (a n).toNat^2 ≤ n

/-- The stronger bound for a least coordinate divisible by a prime above five,
after removing the two families that admit scaled representations. -/
def H2 : Prop := ∀ n p : ℕ, 753 < n → ¬4 ∣ n → ¬9 ∣ n → ¬25 ∣ n →
    p.Prime → 5 < p → p ∣ (a n).toNat → 12 * (a n).toNat^2 ≤ n

set_option maxRecDepth 5000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375204.main := by
  intro small large
  have H : Ladder := by
    intro n hn primitive
    by_cases nine : 9 ∣ n
    · have bound := twelve_square n (Or.inl nine)
      change 6 * (h n)^2 ≤ n
      omega
    by_cases three : (n : ZMod 3) = 2
    · exact six_residues n (Or.inl three)
    by_cases five : (n : ZMod 5) = 2 ∨ (n : ZMod 5) = 3
    · exact small n hn primitive nine three five
    · exact six_residues n (Or.inr (not_or.mp five))
  have E : Exclusion := by
    intro n p hn primitive prime gt divides
    by_cases nine : 9 ∣ n
    · exact twelve_square n (Or.inl nine)
    by_cases tf : 25 ∣ n
    · exact twelve_square n (Or.inr tf)
    exact large n p hn primitive nine tf prime gt divides
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    have hres := record_of_peak (m:=3*4^k) (by rw [pow_height]; positivity) (powers_peak k)
    simpa [pow_height] using hres
  · intro k
    have s : h 43=3 := (h_tab (by decide)).trans (by decide)
    cases k with
    | zero =>
      have hr := record_of_peak (m:=43) (by omega) (seed (by decide) (by decide))
      simpa [s] using hr
    | succ k =>
      have ss : h 172=6 := (h_tab (by decide)).trans (by decide)
      have hk := scale_peak H (m:=172) (seed (by decide) (by decide))
        (by omega) (by rw [ss]; decide) k
      have hr := record_of_peak (m:=4^k*172) (by rw [scale,ss]; positivity) hk
      rw [scale,ss] at hr
      push_cast at hr
      convert hr using 1
      ring
  · intro k
    have ss : h 142=5 := (h_tab (by decide)).trans (by decide)
    have hk := scale_peak H (m:=142) (seed (by decide) (by decide))
      (by omega) (by rw [ss]; decide) k
    have hr := record_of_peak (m:=4^k*142) (by rw [scale,ss]; positivity) hk
    simpa [scale,ss,mul_comm] using hr
  · rintro v hv ⟨m,hm,early⟩ p hp
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have he : h m=v := by unfold h; omega
    have hh : Peak m := by
      intro j hj
      have := early j hj
      unfold h at he ⊢
      omega
    have := smooth_peak E m hh (by omega) p hprime (he ▸ hd)
    simpa using this

end OMA.R_oeis_a375204_R3
