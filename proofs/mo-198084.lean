import OMAStatements.S_mo_198084
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

-- Credit: @Qwert-ly

namespace OMA.S_mo_198084

private lemma stepSide (m : Mirror) (x v : Pt) (d : ℝ) :
    side m (x + d • v) = side m x + d * slope m v := by
  simp [side,slope]
  ring

private lemma normalized (m : Mirror) : slope m (normal m) = 2 := by
  have h : ∀ (c : ℝ), slope m (c • (-m.dy,m.dx)) = c * (m.dx*m.dx + m.dy*m.dy) := by
    intro c
    simp [slope]
    ring
  rw [normal,h,div_mul_cancel₀ _ m.nz]

private lemma invol (m : Mirror) (x : Pt) : reflect m (reflect m x) = x := by
  have h : side m (reflect m x) = -side m x := by
    rw [reflect,sub_eq_add_neg,← neg_smul,stepSide,normalized]
    ring
  rw [reflect,h,neg_smul,sub_neg_eq_add,reflect,sub_add_cancel]

private lemma unfoldStep (m : Mirror) {z : Pt} (h : side m z = 0) (v : Pt) (d : ℝ) :
    reflect m (z + d • v) = z + d • bounce m v := by
  rw [reflect,stepSide,h,zero_add,bounce,smul_sub,smul_smul,add_sub_assoc]

private lemma firstContact (m : Mirror) (x v : Pt) (d D : ℝ)
    (hx : side m x ≠ 0) (hd : 0 < d) (hD : d < D) (hz : side m (x + d • v) = 0) :
    fraction m x (x + D • v) = d / D ∧ contact m x (x + D • v) = x + d • v := by
  rw [stepSide] at hz
  have hn : slope m v ≠ 0 := by
    intro h
    rw [h,mul_zero,add_zero] at hz
    exact hx hz
  have hpos := lt_trans hd hD
  have hs : slope m (D • v) = D * slope m v := by simp [slope]; ring
  have ht : fraction m x (x + D • v) = d / D := by
    rw [fraction,add_sub_cancel_left,hs,div_eq_iff (mul_ne_zero hpos.ne' hn),
      ← mul_assoc,div_mul_cancel₀ _ hpos.ne']
    linarith
  exact ⟨ht,by rw [contact,ht,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hpos.ne']⟩

-- Unfold one reflection at a time, adding the two travel times.
private lemma law (ms : List Mirror) (t : Pt) (w : List Mirror) (s v : Pt) :
    follows ms t w s v ↔ test ms t w s ∧ ∃ D : ℝ, 0 < D ∧ imageOf t w = s + D • v := by
  induction w generalizing s v with
  | nil => simp [follows,test,imageOf,and_assoc]
  | cons m w ih =>
    rw [follows,test,imageOf]
    constructor
    · rintro ⟨hm,hx,z,d,hd,hz,insideZ,clearZ,hw⟩
      obtain ⟨rest,D,hD,he⟩ := (ih z (bounce m v)).mp hw
      have image : reflect m (imageOf t w) = s + (d+D) • v := by
        rw [he,← unfoldStep m insideZ.1,invol,hz,add_smul,add_assoc]
      obtain ⟨hfrac,hpoint⟩ := firstContact m s v d (d+D) hx hd (by linarith)
        (by rw [← hz]; exact insideZ.1)
      rw [image,hfrac,hpoint,← hz]
      exact ⟨⟨hm,hx,div_pos hd (add_pos hd hD),(div_lt_one (add_pos hd hD)).mpr
        (by linarith),insideZ,clearZ,rest⟩,d+D,add_pos hd hD,rfl⟩
    · rintro ⟨⟨hm,hx,hlo,hhi,insideZ,clearZ,rest⟩,D,hD,he⟩
      let d := fraction m s (reflect m (imageOf t w)) * D
      have hz : contact m s (reflect m (imageOf t w)) = s + d • v := by
        unfold d contact
        rw [he,add_sub_cancel_left,smul_smul]
      have hd : d < D := mul_lt_of_lt_one_left hD hhi
      refine ⟨hm,hx,_,d,mul_pos hlo hD,hz,insideZ,clearZ,(ih _ _).mpr
        ⟨rest,D-d,sub_pos.mpr hd,?_⟩⟩
      rw [← unfoldStep m insideZ.1,hz,add_assoc,← add_smul,add_sub_cancel,← he,invol]

variable {ms w : List Mirror} {s t v z : Pt} {m : Mirror} {k : Nat}

private lemma count (h : follows ms t w s v) : w ∈ words ms k ↔ w.length ≤ k := by
  induction w generalizing k s v with
  | nil => cases k <;> simp [words]
  | cons m w ih =>
    obtain ⟨hm,_,_,_,_,_,_,_,tail⟩ := h
    cases k <;> simp [words,hm,ih tail]

private lemma bounded : boundedTest := by
  have ex (ms t w s) : test ms t w s ↔ ∃ v, follows ms t w s v := by
    simp only [law,exists_and_left]
    exact ⟨fun h => ⟨h, ⟨imageOf t w-s,1,zero_lt_one,by simp⟩⟩,And.left⟩
  intro ms s t w
  refine ⟨law ms t w s,ex ..,fun k => ?_⟩
  simp only [ex,← exists_and_left]
  exact exists_congr fun u => exists_congr fun v =>
    and_congr_left fun h => count h

private lemma atGate (x : Pt) : inside gate x ↔ x.2 = 1 ∧ 1 < x.1 ∧ x.1 < 3 := by
  simp [inside,gate,side,slope,along]
  constructor <;> intro h <;> refine ⟨?_,?_,?_⟩ <;> linarith

private lemma flips (v : Pt) : bounce gate v = (v.1,-v.2) := by
  ext <;> norm_num [gate,bounce,slope,normal]
  ring

variable {M B : Nat} {F : List (Nat × Nat)} {ok : ℝ → Prop} {H q : ℝ}

private lemma onLine (h : vertical m) : side m z = 0 ↔ z.1 = m.base.1 := by
  simp [side,slope,h.1,h.2.1,sub_eq_zero]

private lemma turnV (h : vertical m) (v : Pt) :
    bounce m v = (-v.1,v.2) := by
  have nz := h.2.1
  ext <;> simp [bounce,slope,normal,h.1]
  field_simp
  ring

private lemma down (big : 1 < H) (L : layout ms ok)
    (h : follows ms (2,H) w s v)
    (sy : s.2 ≤ 1) (vy : v.2 ≤ 0) : False := by
  induction w generalizing s v with
  | nil =>
    obtain ⟨_,_,d,dp,e⟩ := h
    have g := congrArg Prod.snd e
    simp at g
    nlinarith
  | cons m w ih =>
    obtain ⟨hm,hx,z,d,dp,e,hz,_,tail⟩ := h
    have g := congrArg Prod.snd e
    simp at g
    have zy : z.2 ≤ 1 := by nlinarith
    rcases L.2.1 _ hm with rfl|vm
    · have h1 := ((atGate z).mp hz).1
      have es : s.2 = 1 := by nlinarith
      exact hx (by simp [side,gate,slope,es])
    · rw [turnV vm] at tail
      exact ih tail zy vy

private lemma upward (big : 1 < H) (L : layout ms ok)
    (vy : 0 < v.2)
    (hm : m ∈ ms) (hz : inside m z)
    (tail : follows ms (2,H) w z (bounce m v)) : vertical m := by
  rcases L.2.1 _ hm with rfl|h
  · rw [flips] at tail
    exact (down big L tail ((atGate _).mp hz).1.le (neg_nonpos.mpr vy.le)).elim
  · exact h

-- Measure the vertical rise per unit horizontal displacement by q.
private lemma distance (big : 1 < H) (L : layout ms ok)
    (h : follows ms (2,H) w s v) (sx : s.1 = 0 ∨ s.1 = 4 ∨ s.1 = 2)
    (vy : 0 < v.2) (rate : |v.1| *q = v.2) :
    H-s.2 = (4*(w.length:ℝ)+|s.1-2|)*q ∧
    ∀ i : Nat, i < w.length → ok (H-(4*(i:ℝ)+2)*q) := by
  induction w generalizing s v with
  | nil =>
    obtain ⟨_,_,d,dp,e⟩ := h
    have x := congrArg Prod.fst e
    have y := congrArg Prod.snd e
    simp at x y
    simp [x, y, abs_mul, abs_of_pos dp, mul_assoc, rate]
  | cons m w ih =>
    obtain ⟨hm,hx,z,d,dp,e,hz,_,tail⟩ := h
    have vm := upward big L vy hm hz tail
    have ex := (onLine vm).mp hz.1
    have zx : z.1 = 0 ∨ z.1 = 4 := ex ▸ vm.2.2
    have ne : s.1 ≠ z.1 := by rwa [Ne,ex,← onLine vm]
    rw [turnV vm] at tail
    obtain ⟨total,rest⟩ := ih tail (by tauto) vy (by simpa using rate)
    rw [show |z.1-2| = 2 by rcases zx with i|i <;> norm_num [i]] at total
    rw [List.length_cons,Nat.cast_succ]
    constructor
    · have eq : d * |v.1| = 2+|s.1-2| := by
        rw [← abs_of_pos dp,← abs_mul,← show z.1-s.1=d*v.1 by simp [e]]
        rcases sx with i|i|i <;> rcases zx with j|j <;> simp [i,j] at ne <;> norm_num [i,j]
      rw [e] at total
      simp [← rate,← mul_assoc,eq] at total
      linarith
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact rest i lt
      rw [← total,sub_sub_cancel]
      exact (L.2.2 _ _ zx).mpr ⟨m,hm,vm,hz⟩

private lemma bypass {d : ℝ} (dp : 0 < d)
    (e : z = ((2,0) : Pt) + d • v)
    (far : 1 < z.2 ∨ 1 ≤ |z.1-2|) (h : ¬ obstructs gate (2,0) z) :
    v.2 ≤ |v.1| := by
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  simp at ex ey
  by_contra! sl
  have close : |z.1-2| < z.2 := by
    rw [ex,add_sub_cancel_left,ey,abs_mul,abs_of_pos dp]
    exact mul_lt_mul_of_pos_left sl dp
  have big : 1 < z.2 := far.elim id (fun e => e.trans_lt close)
  have zp : 0 < z.2 := zero_lt_one.trans big
  apply h
  have f : fraction gate (2,0) z = 1/z.2 := by
    simp [fraction,side,gate,slope]
    field_simp
  have ns : slope gate (z-((2,0):Pt)) ≠ 0 := by simp [gate,slope,zp.ne']
  rw [obstructs,if_neg ns,f]
  refine ⟨div_pos zero_lt_one zp,(div_lt_one zp).mpr big,?_⟩
  rw [atGate,contact,f]
  have u := abs_lt.mp close
  simp [← div_eq_inv_mul,zp.ne']
  constructor <;> field_simp <;> linarith

private lemma tracePath (big : 1 < H) (L : layout ms ok)
    (h : follows ms (2,H) w (2,0) v) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ (w.length:ℝ)*q = H/4 ∧
      ∀ i : Nat, i < w.length → ok (H-(4*(i:ℝ)+2)*q) := by
    have vy : 0 < v.2 := lt_of_not_ge (down big L h (by norm_num))
    have fast : v.2 ≤ |v.1| := by
      cases w with
      | nil =>
        obtain ⟨_,free,d,dp,e⟩ := h
        exact bypass dp e (.inl big) (free _ L.1)
      | cons m w =>
        obtain ⟨hm,_,z,d,dp,e,hz,free,tail⟩ := h
        have vm := upward big L vy hm hz tail
        exact bypass dp e
          (.inr (by rw [(onLine vm).mp hz.1];rcases vm.2.2 with i|i <;> norm_num [i])) (free _ L.1)

    have vp := vy.trans_le fast
    obtain ⟨total,hits⟩ := distance big L h (by simp) vy (mul_div_cancel₀ _ vp.ne')
    simp at total
    exact ⟨_,div_pos vy vp,(div_le_one vp).mpr fast,by linarith,hits⟩

private lemma clearLeg (L : layout ms ok) {x y : Pt} (x0 : 0 ≤ x.1) (x4 : x.1 ≤ 4)
    (y0 : 0 ≤ y.1) (y4 : y.1 ≤ 4) (ne : y.1 ≠ x.1) (rise : x.2 < y.2)
    (safe : 1 < x.2 ∨ x = (2,0) ∧ y.1 = 4 ∧ y.2 ≤ 2) :
    freeLeg ms x y := by
  intro m hm
  have ns : slope m (y-x) ≠ 0 := by
    rcases L.2.1 m hm with rfl|vm
    · simp [gate,slope,sub_ne_zero.mpr rise.ne']
    · simp [slope,vm.1,vm.2.1,sub_ne_zero.mpr ne]
  rw [obstructs,if_neg ns]
  rintro ⟨p,q,h⟩
  let t := fraction m x y
  have mid : 0 < (contact m x y).1 ∧ (contact m x y).1 < 4 := by
    change 0 < x.1+t*(y.1-x.1) ∧ x.1+t*(y.1-x.1) < 4
    change 0 < t at p
    change t < 1 at q
    rcases ne.lt_or_gt with e|e
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  rcases L.2.1 _ hm with rfl|vm
  · have e := (atGate _).mp h
    change 0 < t at p
    change x.2+t*(y.2-x.2) = 1 ∧ 1 < x.1+t*(y.1-x.1) ∧ x.1+t*(y.1-x.1) < 3 at e
    rcases safe with a|⟨rfl,r,b⟩
    · nlinarith
    · simp [r] at e
      nlinarith
  · rw [(onLine vm).mp h.1] at mid
    rcases vm.2.2 with i|i <;> linarith

-- From either wall the next full crossing takes four units of time.
-- Only the final leg to the centre takes two.
private lemma buildTail (L : layout ms ok) (hp : 0 < q)
    (j : Nat) (x a : ℝ) (hx : x = 0 ∨ x = 4) (ha : 1 < a)
    (eq : a + (4*(j:ℝ)+2)*q = H)
    (hits : ∀ i : Nat, i < j → ok (H-(4*(i:ℝ)+2)*q)) :
    ∃ w : List Mirror, w.length = j ∧ follows ms (2,H) w (x,a) (1-x/2,q) := by
  induction j generalizing x a with
  | zero =>
    norm_num at eq
    refine ⟨[],rfl,?_,?_,2,by norm_num,?_⟩
    · intro e
      have := congrArg Prod.snd e
      dsimp at this
      linarith
    · refine clearLeg L ?_ ?_ ?_ ?_ ?_ ?_ (.inl ha)
      all_goals dsimp only
      all_goals rcases hx with rfl|rfl <;> norm_num <;> linarith
    · ext <;> simp <;> linarith
  | succ j ih =>
    rw [Nat.cast_succ] at eq
    have hn : 4-x = 0 ∨ 4-x = 4 := by rcases hx with rfl|rfl <;> norm_num
    have h := hits j (by omega)
    rw [show H-(4*(j:ℝ)+2)*q = a+4*q by linarith] at h
    obtain ⟨m,hm,vm,insideM⟩ := (L.2.2 _ _ hn).mp h
    have bx : 4-x = m.base.1 := (onLine vm).mp insideM.1
    obtain ⟨w,hw,follow⟩ := ih (4-x) (a+4*q) hn (by linarith) (by linarith)
      (fun i hi => hits _ (by omega))
    refine ⟨m :: w,by simp [hw],hm,?_,(4-x,a+4*q),4,by norm_num,?_,insideM,?_,?_⟩
    · rw [Ne,onLine vm,← bx]
      rcases hx with rfl|rfl <;> norm_num
    · ext <;> simp
      ring
    · refine clearLeg L ?_ ?_ ?_ ?_ ?_ ?_ (.inl ha)
      all_goals dsimp only
      all_goals rcases hx with rfl|rfl <;> norm_num <;> linarith
    · rw [turnV vm]
      rw [show -(1-x/2) = 1-(4-x)/2 by ring]
      exact follow

private lemma buildPath (L : layout ms ok) (hp : 0 < q) (hq : q ≤ 1)
    (h2 : 1 < 2*q) (m : Nat) (mp : 0 < m) (eq : (4*(m:ℝ))*q = H)
    (hits : ∀ i : Nat, i < m → ok (H-(4*(i:ℝ)+2)*q)) :
    ∃ w v, w.length = m ∧ follows ms (2,H) w (2,0) v := by
  cases m with
  | zero => omega
  | succ j =>
    rw [Nat.cast_succ] at eq
    have h := hits j (by omega)
    rw [show H-(4*(j:ℝ)+2)*q = 2*q by linarith] at h
    obtain ⟨m,hm,vm,insideM⟩ := (L.2.2 4 _ (.inr rfl)).mp h
    have bx : 4 = m.base.1 := (onLine vm).mp insideM.1
    obtain ⟨w,hw,follow⟩ := buildTail (H:=H) L hp j 4 (2*q) (.inr rfl) h2 (by linarith)
      (fun i hi => hits _ (by omega))
    refine ⟨m::w,(1,q),by simp [hw],hm,?_,(4,2*q),2,by norm_num,?_,insideM,?_,?_⟩
    · norm_num [Ne,onLine vm,← bx]
    · ext <;> norm_num
    · apply clearLeg L <;> norm_num <;> linarith
    · rw [turnV vm]
      norm_num at follow ⊢
      exact follow

private lemma corridorTest : prior := by
  refine ⟨bounded,?_⟩
  intro n k
  have big : 1 < height n := by
    unfold height
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have p : 0 < height n := by linarith
  have L : layout (corridor n) (fun a => 0 < a ∧ a < height n) := by
    refine ⟨by simp [corridor],?_,?_⟩
    · simp [corridor,vertical,wall,p.ne']
    · intro x a hx
      rcases hx with rfl|rfl <;>
        norm_num [corridor,vertical,inside,wall,gate,along,side,slope,p.ne',
          mul_pos_iff_of_pos_left p,mul_lt_mul_iff_right₀ p]
  rw [(bounded (corridor n) (2,0) (target n) []).2.2 k]
  constructor
  · rintro ⟨w,v,hk,h⟩
    obtain ⟨q,_,hq,e,_⟩ := tracePath big L h
    unfold height at e
    have a : (n:ℝ)+1 ≤ w.length := by nlinarith [Nat.cast_nonneg (α:=ℝ) w.length]
    exact Nat.le_trans (by exact_mod_cast a) hk
  · intro hk
    obtain ⟨w,v,r,h⟩ := buildPath (H:=height n) (q:=1) L zero_lt_one le_rfl
      (by norm_num) (n+1) (by omega) (by simp [height]) (by
        intro i hi
        have a : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ hi
        unfold height
        constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i])
    exact ⟨w,v,r.le.trans hk,h⟩

-- After scaling by m, the error from replacing m by M is bounded by
-- the gap hypothesis. Consecutive integers p*i+r are then distinguishable.
private lemma holeTest {p r m i : Nat} (pos : 0 < M) (lo : M ≤ m)
    (hi : m < B) (big : 2*B < 3*M) (rr : r < p) (gap : 4*(B-M)*p < M)
    (eq : (m:ℝ)*q = M) :
    hole M p r (4*(M:ℝ)-(4*(i:ℝ)+2)*q) ↔ p*i+r = m := by
  have P : 0 < (M:ℝ) := by exact_mod_cast pos
  have a : (M:ℝ) ≤ m := by exact_mod_cast lo
  have b : (m:ℝ) < B := by exact_mod_cast hi
  have c : 2*(B:ℝ) < 3*M := by exact_mod_cast big
  have d : (r:ℝ) < p := by exact_mod_cast rr
  have e : 4*((B:ℝ)-M)*p < M := by
    rw [← Nat.cast_sub (by omega : M ≤ B)]
    exact_mod_cast gap
  have mp : 0 < (m:ℝ) := P.trans_le a
  have l : -(M:ℝ) < 4*((m:ℝ)-M)*(p-2*(r:ℝ)) ∧
        4*((m:ℝ)-M)*(p-2*(r:ℝ)) < M := by
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) r, Nat.cast_nonneg (α:=ℝ) p]
  unfold hole
  rw [abs_le]
  have z := congrArg (fun x : ℝ => (4*(p:ℝ)*(4*(i:ℝ)+2))*x) eq
  refine Iff.trans (and_congr (mul_le_mul_iff_right₀ mp).symm (mul_le_mul_iff_right₀ mp).symm) ?_
  constructor
  · intro h
    rcases lt_trichotomy (p*i+r) m with lt|eq'|gt
    · have h1 : (p:ℝ)*i+r+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt lt
      nlinarith
    · exact eq'
    · have h1 : (m:ℝ)+1 ≤ (p:ℝ)*i+r := by exact_mod_cast Nat.succ_le_of_lt gt
      nlinarith
  · intro h
    have u : (p:ℝ)*i+r = m := by exact_mod_cast h
    constructor <;> linarith [congrArg (fun x : ℝ => M*x) u]

private lemma solutionGap : gapReduction := by
  intro M B F ms pos ord big valid L
  have P : 0 < (M:ℝ) := by exact_mod_cast pos
  have P1 : 1 ≤ (M:ℝ) := by exact_mod_cast pos
  have H : 1 < 4*(M:ℝ) := by linarith
  constructor
  · rintro ⟨w,v,h⟩
    obtain ⟨q,qp,hq,e,hits⟩ := tracePath H L h
    let m := w.length
    have eq : (m:ℝ)*q = M := by unfold m; linarith
    have lo : M ≤ m := by
      have u : (M:ℝ) ≤ m := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
      exact_mod_cast u
    have hi : m < B := by
      have z := (hits 0 (by omega)).2.1
      norm_num at z
      have r : (m:ℝ) < B := (mul_lt_mul_iff_left₀ qp).mp (by linarith)
      exact_mod_cast r
    refine ⟨m,lo,hi,?_⟩
    rintro ⟨p,r⟩ hd mod
    obtain ⟨pp,rr,gap⟩ := valid (p,r) hd
    dsimp at pp rr gap mod
    have div := Nat.div_lt_self (show 0 < m by omega) pp
    apply (hits (m / p) div).2.2 (p,r) hd
    apply (holeTest pos lo hi big rr gap eq).mpr
    rw [← mod, Nat.add_comm, Nat.mod_add_div]
  · rintro ⟨m,lo,hi,avoid⟩
    have mp : 0 < m := by omega
    have p : 0 < (m:ℝ) := by exact_mod_cast mp
    have l : (M:ℝ) ≤ m := by exact_mod_cast lo
    have b : (m:ℝ) < B := by exact_mod_cast hi
    have c : 2*(B:ℝ) < 3*M := by exact_mod_cast big
    let q := (M:ℝ)/m
    have qp : 0 < q := div_pos P p
    have eq : (m:ℝ)*q = M := mul_div_cancel₀ _ p.ne'
    have hq : q ≤ 1 := (div_le_one p).mpr l
    have h2 : 1 < 2*q := by nlinarith
    refine Exists.imp (fun _ h => Exists.imp (fun _ a => a.2) h)
      (buildPath (H:=4*M) L qp hq h2 m mp (by linarith) ?_)
    intro i hi'
    have u : (i:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hi'
    refine ⟨by nlinarith,by nlinarith [Nat.cast_nonneg (α:=ℝ) i,mul_pos qp (p.trans b)],?_⟩
    rintro ⟨d,r⟩ hd gap
    obtain ⟨dp,rr,small⟩ := valid (d,r) hd
    dsimp at rr
    have e := (holeTest (i:=i) pos lo hi big rr small eq).mp gap
    apply avoid _ hd
    change m % d = r
    rw [← e,Nat.mul_add_mod,Nat.mod_eq_of_lt rr]

end OMA.S_mo_198084
open OMA.S_mo_198084
theorem OMA.solution : type_of% @OMA.S_mo_198084.main := by
  exact ⟨corridorTest,solutionGap⟩
