import OMAReductions.R_mo_337031_c2_R2
-- Credit: @Qwert-ly

open OMA.S_mo_337031_c2 OMA.R_mo_337031_c2_R2 Filter Topology TopologicalSpace
open scoped ContDiff

noncomputable section
namespace Prefix
open Classical
variable {n : ℕ} {p T : ℝ}

abbrev Ordered {m : ℕ} (I : Fin m → Segment T) :=
  ∀ a b, a < b → (I a).val.2 ≤ (I b).val.1

def lp {m : ℕ} (q : ℝ) (f : Fin m → ℝ) := (∑ i, |f i| ^ q) ^ q⁻¹

def Q (j : Fin ⌊p⌋₊) := p / ((j.val : ℝ) + 1)

lemma qone (hp : 1 ≤ p) (j : Fin ⌊p⌋₊) : 1 ≤ Q j := by
  apply (one_le_div (by positivity : 0 < (j.val : ℝ) + 1)).2
  exact le_trans (by exact_mod_cast j.isLt : (j.val : ℝ) + 1 ≤ (⌊p⌋₊ : ℝ))
    (Nat.floor_le (by linarith))

def D (X Y : Increments n p T) (d : ℝ) :=
  ∀ j w (m : ℕ) (I : Fin m → Segment T), Ordered I →
    lp (Q j) (fun i => X j w (I i) - Y j w (I i)) ≤ d

variable {X Y Z : Increments n p T} {d e : ℝ}

lemma D.trans (h : D X Y d) (k : D Y Z e) (hp : 1 ≤ p) : D X Z (d+e) := by
  intro j w m I ho
  have a := (Real.Lp_add_le Finset.univ (fun i => X j w (I i) - Y j w (I i))
    (fun i => Y j w (I i) - Z j w (I i)) (qone hp j)).trans
      (by rw [one_div]; exact add_le_add (h j w m I ho) (k j w m I ho) :
        _ ≤ d + e)
  simpa only [sub_add_sub_cancel, one_div, lp] using a

lemma D.symm (h : D X Y d) : D Y X d := by
  intro j w m I ho
  simpa only [lp, abs_sub_comm] using h j w m I ho

lemma D.mono (h : D X Y d) (he : d ≤ e) : D X Y e :=
  fun j w m I ho => (h j w m I ho).trans he

lemma D.point (h : D X Y d) (hp : 1 ≤ p) (j w I) : |X j w I - Y j w I| ≤ d := by
  have a := h j w 1 (fun _ => I) (by intro a b h; omega)
  unfold lp at a
  rw [Fin.sum_univ_one, Real.rpow_rpow_inv (abs_nonneg _) (zero_lt_one.trans_le
    (qone hp j)).ne'] at a
  exact a

lemma D.refl (X : Increments n p T) (hp : 1 ≤ p) : D X X 0 := by
  intro j w m I _
  have h := zero_lt_one.trans_le (qone hp j)
  simp [lp, Real.zero_rpow h.ne', Real.zero_rpow (inv_pos.mpr h).ne']

lemma smallD (hp : 1 ≤ p) (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ ∀ X Y : Increments n p T, near X Y e → D X Y d := by
  obtain ⟨e,he,he'⟩ := small_common (fun j : Fin ⌊p⌋₊ => d ^ Q j)
    (fun j => Real.rpow_pos_of_pos hd _)
  refine ⟨e,he,?_⟩
  rintro X Y ⟨b,hb,hbe,h⟩ j w m I ho
  have hq := zero_lt_one.trans_le (qone hp j)
  exact (Real.rpow_le_rpow (by positivity) ((h j w m I ho).trans
    (hbe.trans (he' j)).le) (inv_pos.mpr hq).le).trans_eq (Real.rpow_rpow_inv hd.le hq.ne')

lemma approx (hp : 1 ≤ p) (x : Geometric n p T) (hd : 0 < d) :
    ∃ f, (∀ i, ContDiff ℝ ∞ (f i)) ∧ D x.val (lift p T f) d := by
  obtain ⟨e,he,a⟩ := smallD (n := n) (T := T) hp hd
  obtain ⟨f,hf,h⟩ := x.property _ he
  exact ⟨f,hf,a _ _ h⟩

lemma geo (hp : 1 ≤ p) (h : ∀ d : ℝ, 0 < d →
    ∃ f, (∀ i, ContDiff ℝ ∞ (f i)) ∧ D X (lift p T f) d) :
    ∀ e : ℝ, 0 < e → ∃ f, (∀ i, ContDiff ℝ ∞ (f i)) ∧ near X (lift p T f) e := by
  intro e he
  obtain ⟨d,hd,hd'⟩ := small_common (fun j : Fin ⌊p⌋₊ => (e/2) ^ (Q j)⁻¹)
    (fun j => Real.rpow_pos_of_pos (half_pos he) _)
  obtain ⟨f,hf,a⟩ := h d hd
  refine ⟨f,hf,_,(half_pos he).le,half_lt_self he,fun j w m I ho => ?_⟩
  apply (Real.rpow_le_rpow_iff (by positivity) (half_pos he).le
    (inv_pos.mpr (zero_lt_one.trans_le (qone hp j)))).mp
  exact (a j w m I ho).trans (hd' j).le

local instance vtop : TopologicalSpace (Geometric n p T) := variationTopology n p T

lemma ball (hp : 1 ≤ p) (x : Geometric n p T) (hd : 0 < d) :
    ∀ᶠ y : Geometric n p T in 𝓝 x, D x.val y.val d := by
  obtain ⟨e,he,a⟩ := smallD (n := n) (T := T) hp hd
  have op : IsOpen {y : Geometric n p T | near x.val y.val e} :=
    GenerateOpen.basic _ ⟨x,e,he,rfl⟩
  have xx : near x.val x.val e := by
    refine ⟨0,le_rfl,he,?_⟩
    intro j w m I _
    simp [show p / ((j.val : ℝ) + 1) = Q j from rfl,
      Real.zero_rpow (zero_lt_one.trans_le (qone hp j)).ne']
  filter_upwards [op.mem_nhds xx] with y hy using a _ _ hy

lemma basis (hp : 1 ≤ p) (x : Geometric n p T) (V : Set (Geometric n p T)) (hv : V ∈ 𝓝 x) :
    ∃ d : ℝ, 0 < d ∧ ∀ y : Geometric n p T, D x.val y.val d → y ∈ V := by
  obtain ⟨U,hU,hopen,hx⟩ := mem_nhds_iff.mp hv
  suffices ∀ U : Set (Geometric n p T), IsOpen U → x ∈ U →
      ∃ d : ℝ, 0 < d ∧ ∀ y : Geometric n p T, D x.val y.val d → y ∈ U by
    obtain ⟨d,hd,a⟩ := this U hopen hx
    exact ⟨d,hd,fun y h => hU (a y h)⟩
  intro W hW
  change GenerateOpen _ W at hW
  induction hW with
  | basic W h =>
    obtain ⟨z,e,_,rfl⟩ := h
    rintro ⟨b,hb,hbe,a⟩
    obtain ⟨c,hbc,hce⟩ := exists_between hbe
    obtain ⟨d,hd,h⟩ := small_common (fun j : Fin ⌊p⌋₊ => c ^ (Q j)⁻¹ - b ^ (Q j)⁻¹)
      (fun j => sub_pos.mpr (Real.rpow_lt_rpow hb hbc
        (inv_pos.mpr (zero_lt_one.trans_le (qone hp j)))))
    refine ⟨d,hd,fun y hy => ⟨c,hb.trans hbc.le,hce,fun j w m I ho => ?_⟩⟩
    have q := inv_pos.mpr (zero_lt_one.trans_le (qone hp j))
    apply (Real.rpow_le_rpow_iff (by positivity) (hb.trans hbc.le) q).mp
    have r := Real.Lp_add_le Finset.univ (fun i => z.val j w (I i) - x.val j w (I i))
      (fun i => x.val j w (I i) - y.val j w (I i)) (qone hp j)
    simp only [sub_add_sub_cancel, one_div] at r
    exact r.trans ((add_le_add (Real.rpow_le_rpow (by positivity)
      (a j w m I ho) q.le) (hy j w m I ho)).trans (by linarith only [h j]))
  | univ => exact fun _ => ⟨1,one_pos,fun _ _ => trivial⟩
  | inter A B _ _ ha hb =>
    intro h
    obtain ⟨a,ha,ra⟩ := ha h.1
    obtain ⟨b,hb,rb⟩ := hb h.2
    exact ⟨min a b,lt_min ha hb,fun y hy =>
      ⟨ra y (hy.mono (min_le_left _ _)),rb y (hy.mono (min_le_right _ _))⟩⟩
  | sUnion A _ ih =>
    rintro ⟨U,hU,hx⟩
    obtain ⟨d,hd,a⟩ := ih U hU hx
    exact ⟨d,hd,fun y h => Set.mem_sUnion_of_mem (a y h) hU⟩

def rev (W : ℕ → Fin n) (k : ℕ) (i : Fin k) := W (k - 1 - i.val)

def extendW {k : ℕ} (w : Fin (k+1) → Fin n) (i : ℕ) :=
  w ⟨k - i, by omega⟩

lemma rev_ext {k : ℕ} (w : Fin (k+1) → Fin n) : rev (extendW w) (k+1) = w := by
  funext i
  unfold rev extendW
  congr 1
  exact Fin.ext (by simp; omega)

def get (X : Increments n p T) (s t : ℝ) (W : ℕ → Fin n) : ℕ → ℝ
  | 0 => 1
  | k+1 => if h : k < ⌊p⌋₊ ∧ 0 ≤ s ∧ s < t ∧ t ≤ T then
      X ⟨k,h.1⟩ (rev W (k+1)) ⟨(s,t),h.2⟩ else 0

lemma get_lift (f : Fin n → ℝ → ℝ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T)
    (W : ℕ → Fin n) (k : ℕ) (hk : k ≤ ⌊p⌋₊) :
    get (lift p T f) s t W k = coord f s k (rev W k) t := by
  cases k with
  | zero => simp [get,coord]
  | succ k =>
    rcases hst.eq_or_lt with rfl | h
    · simp [get, coord]
    · rw [get, dif_pos ⟨hk,hs,h,ht⟩]
      rfl

lemma changeD {f : ℝ → ℝ} {x y z : ℝ} (h : HasDerivAt f y x) (e : y = z) :
    HasDerivAt f z x := e ▸ h

def P (i : ℕ) (x : ℝ) := x ^ i / i.factorial

@[simp] lemma P0 (x : ℝ) : P 0 x = 1 := by simp [P]
@[simp] lemma Pz (i : ℕ) : P (i+1) 0 = 0 := by simp [P]

lemma dP {h : ℝ → ℝ} {u v : ℝ} (dh : HasDerivAt h v u) (i : ℕ) :
    HasDerivAt (fun x => P i (h x)) (P (i-1) (h u) * v * (if i = 0 then 0 else 1)) u := by
  cases i with
  | zero => simpa using (hasDerivAt_const u (1 : ℝ))
  | succ i =>
    refine changeD ((dh.fun_pow (i+1)).div_const (↑(i+1).factorial)) ?_
    simp [P,Nat.factorial_succ]
    have hi : (i.factorial : ℝ) ≠ 0 := by positivity
    have hj : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp

def mix (k : ℕ) (z : ℝ) (A : ℕ → ℝ) :=
  ∑ i ∈ Finset.range (k+1), P i z * A (k-i)

@[simp] lemma mix_zero (k : ℕ) (A : ℕ → ℝ) : mix k 0 A = A k := by
  simp [mix, Finset.sum_range_succ']

abbrev Sm (f : Fin n → ℝ → ℝ) := ∀ i, ContDiff ℝ ∞ (f i)

lemma chainC {f : Fin n → ℝ → ℝ} (hf : Sm f) (s : ℝ) (W : ℕ → Fin n)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (coord f s (k+1) (rev W (k+1)))
      (coord f s k (rev (fun i => W (i+1)) k) t * deriv (f (W 0)) t) t := by
  have w : (fun i : Fin k => rev W (k+1) i.castSucc) = rev (fun i => W (i+1)) k := by
    funext i
    unfold rev
    congr 1
    simp
    omega
  have l : rev W (k+1) (Fin.last k) = W 0 := by simp [rev]
  have c := (coordContinuous hf s k (rev (fun i => W (i+1)) k)).mul
    ((hf (W 0)).continuous_deriv (by simp))
  rw [show coord f s (k+1) (rev W (k+1)) = fun u =>
    ∫ v in s..u, coord f s k (rev (fun i => W (i+1)) k) v * deriv (f (W 0)) v by
      funext u; rw [coord,w,l]]
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable s t)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

structure Slot (T : ℝ) where
  g : ℝ → ℝ
  h : ℝ → ℝ
  a : ℝ
  ha : 0 ≤ a
  atT : a ≤ T
  sg : ContDiff ℝ ∞ g
  sh : ContDiff ℝ ∞ h
  mg : Monotone g
  mh : Monotone h
  ga : ∀ u, 0 ≤ u → u ≤ a → g u = 0
  gt : g T = T
  h0 : h 0 = 0
  ht : h T ≤ 1
  flat : ∀ u, a < u → deriv h u = 0
  tail : ∀ u, a ≤ u → h u = h T

namespace Slot
variable (S : Slot T)

def act (f : Fin n → ℝ → ℝ) (i : Fin n) (u : ℝ) := f i (S.g u) + S.h u

lemma smooth {f : Fin n → ℝ → ℝ} (hf : Sm f) : Sm (S.act f) :=
  fun i => ((hf i).comp S.sg).add S.sh

lemma formula {f : Fin n → ℝ → ℝ} (hf : Sm f) (s : ℝ) (hs : 0 ≤ s) (k : ℕ)
    (W : ℕ → Fin n) (t : ℝ) (hst : s ≤ t) :
    coord (S.act f) s k (rev W k) t =
      mix k (S.h t - S.h s) (fun m => coord f (S.g s) m (rev W m) (S.g t)) := by
  induction k generalizing t W with
  | zero => simp [mix, coord]
  | succ k ih =>
    let V := fun i => W (i+1)
    let A (m : ℕ) (u : ℝ) := coord f (S.g s) m (rev W m) (S.g u)
    let B (m : ℕ) (u : ℝ) := coord f (S.g s) m (rev V m) (S.g u)
    let z (u : ℝ) := S.h u - S.h s
    let F (u : ℝ) := mix (k+1) (z u) (fun m => A m u)
    have ini : F s = 0 := by simp [F,z,A,coord]
    have der (u : ℝ) (hu : u ∈ Set.uIcc s t) :
        HasDerivAt F (coord (S.act f) s k (rev V k) u * deriv (S.act f (W 0)) u) u := by
      rw [Set.uIcc_of_le hst] at hu
      let v := deriv (f (W 0)) (S.g u) * deriv S.g u
      have dg := (S.sg.differentiable (by simp) u).hasDerivAt
      have dh := (S.sh.differentiable (by simp) u).hasDerivAt
      have da (m : ℕ) : HasDerivAt (A m)
          (B (m-1) u * v * (if m = 0 then 0 else 1)) u := by
        cases m with
        | zero => simpa [A,coord] using (hasDerivAt_const u (1 : ℝ))
        | succ m =>
          refine changeD ((chainC hf (S.g s) W m (S.g u)).comp u dg) ?_
          simp [B, V, v, mul_assoc]
      have df := HasDerivAt.fun_sum (u := Finset.range (k+1+1))
        (fun i _ => (dP (dh.sub_const (S.h s)) i).mul (da (k+1-i)))
      have dv : deriv (S.act f (W 0)) u = v + deriv S.h u :=
        ((((hf (W 0)).differentiable (by simp) (S.g u)).hasDerivAt.comp u dg).add dh).deriv
      rw [dv,ih V u hu.1]
      refine changeD df ?_
      rw [Finset.sum_add_distrib, add_comm v, mul_add]
      congr 1
      · by_cases h : S.a < u
        · simp [S.flat u h]
        have gu := S.ga u (hs.trans hu.1) (le_of_not_gt h)
        have gs := S.ga s hs (hu.1.trans (le_of_not_gt h))
        have eq (l : ℕ) (R : ℕ → Fin n) :
            mix l (z u) (fun m => coord f (S.g s) m (rev R m) (S.g u)) = P l (z u) := by
          unfold mix
          rw [Finset.sum_range_succ]
          have hz : ∀ i ∈ Finset.range l, coord f (S.g s) (l-i) (rev R (l-i)) (S.g u) = 0 := by
            intro i hi
            have hi' := Finset.mem_range.mp hi
            have hm : l-i ≠ 0 := by omega
            generalize l-i = m at hm ⊢
            cases m with
            | zero => omega
            | succ m => simp [gs,gu,coord]
          rw [Finset.sum_eq_zero (fun i hi => mul_eq_zero_of_right _ (hz i hi))]
          rw [Nat.sub_self]
          simp [coord]
        rw [Finset.sum_range_succ]
        have hz : ∀ i ∈ Finset.range (k+1), A (k+1-i) u = 0 := by
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hm : k+1-i ≠ 0 := by omega
          generalize k+1-i = m at hm ⊢
          cases m with
          | zero => contradiction
          | succ m => simp [A,gs,gu,coord]
        rw [Finset.sum_eq_zero (fun i hi => mul_eq_zero_of_right _ (hz i hi)), eq k V]
        rw [Nat.sub_self]
        simp [A,coord,z]
      · rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
        unfold mix
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [if_neg (show k+1-i ≠ 0 by omega), show k+1-i-1 = k-i by omega]
        simp [B,mul_assoc]
    have c := (coordContinuous (S.smooth hf) s k (rev V k)).mul
      (((S.smooth hf) (W 0)).continuous_deriv (by simp))
    have l := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => chainC (S.smooth hf) s W k u) (c.intervalIntegrable s t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (c.intervalIntegrable s t),
      ini, sub_zero, show coord (S.act f) s (k+1) (rev W (k+1)) s = 0 by simp [coord],
      sub_zero] at l
    exact l.symm

def op (X : Increments n p T) : Increments n p T := fun j w I =>
  mix (j.val+1) (S.h I.val.2 - S.h I.val.1)
    (get X (S.g I.val.1) (S.g I.val.2) (extendW w))

lemma ends (I : Segment T) :
    0 ≤ S.g I.val.1 ∧ S.g I.val.1 ≤ S.g I.val.2 ∧ S.g I.val.2 ≤ T :=
  ⟨(S.ga 0 le_rfl S.ha).symm.trans_le (S.mg I.property.1), S.mg I.property.2.1.le,
    (S.mg I.property.2.2).trans_eq S.gt⟩

lemma op_lift {f : Fin n → ℝ → ℝ} (hf : Sm f) :
    S.op (lift p T f) = lift p T (S.act f) := by
  funext j w I
  obtain ⟨hs,hst,ht⟩ := S.ends I
  have h := S.formula hf I.val.1 I.property.1 (j.val+1) (extendW w) I.val.2 I.property.2.1.le
  rw [rev_ext] at h
  refine Eq.trans ?_ h.symm
  unfold op mix
  apply Finset.sum_congr rfl
  intro i _
  rw [get_lift f _ _ hs hst ht _ _ (by omega)]

lemma tail_eq (X : Increments n p T) (j : Fin ⌊p⌋₊) (w : Fin (j.val+1) → Fin n)
    (I : Segment T) (ha : S.a ≤ I.val.1) (hlt : S.g I.val.1 < S.g I.val.2) :
    S.op X j w I = X j w ⟨(S.g I.val.1,S.g I.val.2),
      (S.ends I).1,hlt,(S.ends I).2.2⟩ := by
  simp only [op,S.tail _ ha,S.tail _ (ha.trans I.property.2.1.le),sub_self,mix_zero,get,
    dif_pos (show j.val < ⌊p⌋₊ ∧ 0 ≤ S.g I.val.1 ∧ S.g I.val.1 < S.g I.val.2 ∧
      S.g I.val.2 ≤ T from ⟨j.isLt,(S.ends I).1,hlt,(S.ends I).2.2⟩), rev_ext]

lemma recover (R : Slot T) (hg : S.g = R.g) (ha : S.a = R.a)
    (h : D (S.op X) (R.op Y) d) : D X Y d := by
  have ex (s : Set.Icc (0 : ℝ) T) : ∃ u ∈ Set.Icc S.a T, S.g u = s.val :=
    intermediate_value_Icc S.atT S.sg.continuous.continuousOn
      (by rw [S.ga _ S.ha le_rfl,S.gt]; exact s.property)
  choose v hv he using ex
  have mono : StrictMono v := by
    intro x y hxy
    apply lt_of_not_ge
    intro h'
    have l := S.mg h'
    rw [he,he] at l
    exact (not_le.mpr hxy) l
  let l (I : Segment T) : Set.Icc (0 : ℝ) T :=
    ⟨I.val.1,I.property.1,I.property.2.1.le.trans I.property.2.2⟩
  let r (I : Segment T) : Set.Icc (0 : ℝ) T :=
    ⟨I.val.2,I.property.1.trans I.property.2.1.le,I.property.2.2⟩
  let J (I : Segment T) : Segment T :=
    ⟨(v (l I),v (r I)),S.ha.trans (hv _).1,mono (show l I < r I from I.property.2.1),(hv _).2⟩
  have eq (P : Slot T) (g : S.g = P.g) (a : S.a = P.a) (Z : Increments n p T)
      (j w I) : P.op Z j w (J I) = Z j w I := by
    have left : P.g (J I).val.1 = I.val.1 := by rw [← g]; exact he (l I)
    have right : P.g (J I).val.2 = I.val.2 := by rw [← g]; exact he (r I)
    rw [P.tail_eq _ _ _ _ (a ▸ (hv (l I)).1)
      (by rw [left,right]; exact I.property.2.1)]
    congr 1
    exact Subtype.ext (Prod.ext left right)
  intro j w m I ho
  have b := h j w m (fun i => J (I i))
    (fun i k hik => mono.monotone (show r (I i) ≤ l (I k) from ho i k hik))
  simp_rw [eq S rfl rfl,eq R hg ha] at b
  exact b
end Slot

lemma telescope {m : ℕ} (I : Fin m → Segment T) (ho : Ordered I)
    (f : ℝ → ℝ) (hf : MonotoneOn f (Set.Icc 0 T)) (hT : 0 ≤ T) :
    ∑ i, (f (I i).val.2 - f (I i).val.1) ≤ f T - f 0 := by
  suffices ∀ t ∈ Set.Icc 0 T, (∀ i, (I i).val.2 ≤ t) →
      ∑ i, (f (I i).val.2 - f (I i).val.1) ≤ f t - f 0 from
    this T ⟨hT,le_rfl⟩ (fun i => (I i).property.2.2)
  induction m with
  | zero =>
    intro t ht _
    simpa using sub_nonneg.mpr (hf ⟨le_rfl,hT⟩ ht ht.1)
  | succ m ih =>
    intro t ht hb
    rw [Fin.sum_univ_castSucc]
    let l := Fin.last m
    obtain ⟨hs,hst,he⟩ := (I l).property
    have a := ih (fun i => I i.castSucc)
      (fun i j h => ho _ _ (Fin.castSucc_lt_castSucc_iff.mpr h))
      _ ⟨hs,hst.le.trans he⟩ (fun i => ho _ _ (Fin.castSucc_lt_last i))
    exact (add_le_add_left a _).trans (by
      change f (I l).val.1 - f 0 + (f (I l).val.2 - f (I l).val.1) ≤ _
      linarith [hf ⟨hs.trans hst.le,he⟩ ht (hb l)])

lemma mix_est (k : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (A B : ℕ → ℝ) (_hd : 0 ≤ d) (h : ∀ i ≤ k, |A i - B i| ≤ d) :
    |mix k z A - mix k z B - (A k - B k)| ≤ k * d * z := by
  simp only [mix, Finset.sum_range_succ', P0,one_mul,tsub_zero,add_sub_add_comm,
    add_sub_cancel_right, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have b (i : ℕ) : |P (i+1) z| ≤ z := by
    have hf : (1 : ℝ) ≤ ↑(i+1).factorial := by exact_mod_cast Nat.factorial_pos (i+1)
    rw [P,abs_of_nonneg (by positivity)]
    apply (div_le_self (by positivity) hf).trans
    rw [pow_succ]
    exact mul_le_of_le_one_left hz (pow_le_one₀ hz hz')
  refine (Finset.sum_le_sum (s := Finset.range k) (g := fun _ => z*d) ?_).trans ?_
  · intro i _
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (b i) (h _ (Nat.sub_le _ _)) (abs_nonneg _) hz
  · simp; nlinarith

namespace Slot

variable (S : Slot T)

lemma pull (hp : 1 ≤ p) (h : D X Y d) (j : Fin ⌊p⌋₊) (w : Fin (j.val+1) → Fin n)
    {m : ℕ} (I : Fin m → Segment T) (ho : Ordered I) :
    lp (Q j) (fun i =>
      get X (S.g (I i).val.1) (S.g (I i).val.2) (extendW w) (j.val+1) -
      get Y (S.g (I i).val.1) (S.g (I i).val.2) (extendW w) (j.val+1)) ≤ d := by
  let R (i : Fin m) := S.g (I i).val.1 < S.g (I i).val.2
  let U := Finset.univ.filter R
  let v := U.orderIsoOfFin rfl
  have hv (i : Fin U.card) : R (v i).val := (Finset.mem_filter.mp (v i).property).2
  let J (i : Fin U.card) : Segment T :=
    ⟨(S.g (I (v i)).val.1,S.g (I (v i)).val.2),
      (S.ends _).1,hv i,(S.ends _).2.2⟩
  have hh := h j w _ J (fun a b hab => S.mg (ho _ _
    (show (v a).val < (v b).val from v.strictMono hab)))
  unfold lp
  rw [← Finset.sum_filter_of_ne (p := R) (by
    intro i _ hi
    by_contra hn
    simp [get,show ¬ S.g (I i).val.1 < S.g (I i).val.2 from hn,
      Real.zero_rpow (zero_lt_one.trans_le (qone hp j)).ne'] at hi)]
  rw [← Finset.sum_finset_coe]
  erw [← Equiv.sum_comp v.toEquiv]
  refine le_trans (le_of_eq (congrArg (fun a : ℝ => a ^ (Q j)⁻¹)
    (Finset.sum_congr rfl ?_))) hh
  intro i _
  have ok : j.val < ⌊p⌋₊ ∧ 0 ≤ S.g (I (v i)).val.1 ∧
      S.g (I (v i)).val.1 < S.g (I (v i)).val.2 ∧ S.g (I (v i)).val.2 ≤ T :=
    ⟨j.isLt,(S.ends _).1,hv i,(S.ends _).2.2⟩
  simp only [OrderIso.coe_toEquiv,get,dif_pos ok,rev_ext]
  rfl

lemma bound (hp : 1 ≤ p) (hd : 0 ≤ d) (h : D X Y d) :
    D (S.op X) (S.op Y) (d + ((⌊p⌋₊ : ℝ) * d)) := by
  intro j w m I ho
  let A (Z : Increments n p T) (i : Fin m) :=
    get Z (S.g (I i).val.1) (S.g (I i).val.2) (extendW w)
  let f (i : Fin m) := A X i (j.val+1) - A Y i (j.val+1)
  let g (i : Fin m) := S.op X j w (I i) - S.op Y j w (I i)
  have a := Real.Lp_add_le Finset.univ f (fun i => g i - f i) (qone hp j)
  simp only [add_sub_cancel,one_div] at a
  refine a.trans (add_le_add (S.pull hp h j w I ho) ((sum_power _ (qone hp j)).trans ?_))
  have bt := telescope I ho S.h (S.mh.monotoneOn _) (S.ha.trans S.atT)
  rw [S.h0,sub_zero] at bt
  let C := (⌊p⌋₊ : ℝ) * d
  refine le_trans ?_ (mul_le_of_le_one_right (show 0 ≤ C by unfold C; positivity)
    (bt.trans S.ht))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hs,hst,ht⟩ := (I i).property
  have hz := sub_nonneg.mpr (S.mh hst.le)
  have h0 := S.mh hs
  rw [S.h0] at h0
  have hz' := (sub_le_self _ h0).trans ((S.mh ht).trans S.ht)
  refine (mix_est (j.val+1) hz hz' (A X i) (A Y i) hd ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast j.isLt : ((j.val+1 : ℕ) : ℝ) ≤ ⌊p⌋₊) hd) hz)
  rintro (_|k) _
  · simpa [A,get] using hd
  unfold A
  rw [get,get]
  split
  · exact h.point hp _ _ _
  · simpa using hd

def mapG (hp : 1 ≤ p) (x : Geometric n p T) : Geometric n p T :=
  ⟨S.op x.val,geo hp (by
    intro d hd
    have a : 0 < 1 + (⌊p⌋₊ : ℝ) := by positivity
    obtain ⟨f,hf,h⟩ := approx hp x (div_pos hd a)
    refine ⟨S.act f,S.smooth hf,?_⟩
    rw [← S.op_lift hf]
    exact (S.bound hp (div_pos hd a).le h).mono
      (by rw [← one_add_mul, mul_div_cancel₀ _ a.ne']) )⟩
end Slot

lemma ev {f : Fin n → ℝ → ℝ} (hf : Sm f) (T : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i u, u ∈ Set.Icc 0 T → |deriv (f i) u| ≤ M := by
  let v (i : Fin n) : C(Set.Icc (0 : ℝ) T,ℝ) :=
    ⟨fun u => deriv (f i) u, ((hf i).continuous_deriv (by simp)).comp continuous_subtype_val⟩
  exact ⟨‖v‖,norm_nonneg _,fun i u hu => ((v i).norm_coe_le_norm ⟨u,hu⟩).trans
    (norm_le_pi_norm v i)⟩

lemma integralBound {f E : ℝ → ℝ} {s t A B : ℝ} (hst : s ≤ t)
    (hf : Continuous f) (he : ContDiff ℝ ∞ E)
    (h : ∀ u ∈ Set.Icc s t, |f u| ≤ A * deriv E u + B) :
    |∫ u in s..t, f u| ≤ A * (E t - E s) + B * (t-s) := by
  have c := he.continuous_deriv (by simp)
  apply (intervalIntegral.abs_integral_le_integral_abs hst).trans
  have r := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hst
    (hf.abs.intervalIntegrable s t) (((c.const_mul A).add continuous_const).intervalIntegrable s t) h
  simp only [Pi.add_apply] at r
  rw [intervalIntegral.integral_add ((c.const_mul A).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub (fun u _ => he.differentiable (by simp) u)
      (c.intervalIntegrable _ _),intervalIntegral.integral_const, smul_eq_mul,mul_comm (t-s)] at r
  exact r

lemma estimate (n k : ℕ) {M : ℝ} (hm : 0 ≤ M) (ht : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : Fin n → ℝ → ℝ) (E : ℝ → ℝ),
    Sm x → Sm y → ContDiff ℝ ∞ E → MonotoneOn E (Set.Icc 0 T) → E T - E 0 ≤ 1 →
    (∀ i u, u ∈ Set.Icc 0 T → |deriv (y i) u| ≤ M ∧
      |deriv (x i) u - deriv (y i) u| ≤ deriv E u) →
    ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ w : Fin k → Fin n,
      |coord x s k w t| ≤ C ∧
      |coord x s k w t - coord y s k w t| ≤ C * (E t - E s) := by
  induction k with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    intro x y E _ _ _ me _ _ s t hs hst htt w
    simp [coord, me ⟨hs,hst.trans htt⟩ ⟨hs.trans hst,htt⟩ hst]
  | succ k ih =>
    obtain ⟨C,hC,ih⟩ := ih
    refine ⟨C + C*M*T,by positivity,?_⟩
    intro x y E hx hy he me et h s t hs hst htt w
    let v := fun i : Fin k => w i.castSucc
    let l := w (Fin.last k)
    let f (z : Fin n → ℝ → ℝ) (u : ℝ) := coord z s k v u * deriv (z l) u
    have c (z : Fin n → ℝ → ℝ) (hz : Sm z) : Continuous (f z) :=
      (coordContinuous hz s k v).mul ((hz l).continuous_deriv (by simp))
    have ds := me ⟨le_rfl,ht⟩ ⟨hs,hst.trans htt⟩ hs
    have dt := me ⟨hs.trans hst,htt⟩ ⟨ht,le_rfl⟩ htt
    have de := sub_nonneg.mpr (me ⟨hs,hst.trans htt⟩ ⟨hs.trans hst,htt⟩ hst)
    have aux (u : ℝ) (hu : u ∈ Set.Icc s t) :
        |f x u| ≤ C * deriv E u + C*M ∧
        |f x u - f y u| ≤ C * deriv E u + C * (E t - E s) * M := by
      have uu : u ∈ Set.Icc 0 T := ⟨hs.trans hu.1,hu.2.trans htt⟩
      obtain ⟨hyu,hdu⟩ := h l u uu
      obtain ⟨a,b⟩ := ih x y E hx hy he me et h _ _ hs hu.1 uu.2 v
      have du := me uu ⟨hs.trans hst,htt⟩ hu.2
      unfold f
      constructor
      · rw [abs_mul,← mul_add]
        apply mul_le_mul a _ (abs_nonneg _) hC.le
        exact (abs_sub_abs_le_abs_sub (deriv (x l) u) (deriv (y l) u)).trans hdu |>
          fun h' => by linarith
      · rw [show coord x s k v u * deriv (x l) u - coord y s k v u * deriv (y l) u =
            coord x s k v u * (deriv (x l) u - deriv (y l) u) +
            (coord x s k v u - coord y s k v u) * deriv (y l) u by ring]
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul a hdu (abs_nonneg _) hC.le)
          (mul_le_mul (b.trans (mul_le_mul_of_nonneg_left (sub_le_sub du le_rfl) hC.le))
            hyu (abs_nonneg _) (mul_nonneg hC.le de))
    have a := integralBound hst (c x hx) he (fun u hu => (aux u hu).1)
    have b := integralBound hst ((c x hx).sub (c y hy)) he (fun u hu => (aux u hu).2)
    simp only [Pi.sub_apply] at b
    rw [intervalIntegral.integral_sub ((c x hx).intervalIntegrable _ _)
      ((c y hy).intervalIntegrable _ _)] at b
    rw [coord,coord]
    constructor
    · exact a.trans (add_le_add (mul_le_of_le_one_right hC.le (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    · apply b.trans
      rw [add_mul]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (show t-s ≤ T by linarith)
        (by positivity)).trans_eq (by ring))

lemma stable (hp : 1 ≤ p) (hT : 0 < T) {y : Fin n → ℝ → ℝ} (hy : Sm y) (hd : 0 < d) :
    ∃ e : ℝ, 0 < e ∧ ∀ (x : Fin n → ℝ → ℝ) (E : ℝ → ℝ),
      Sm x → ContDiff ℝ ∞ E → E T - E 0 ≤ e →
      (∀ i u, u ∈ Set.Icc 0 T → |deriv (x i) u - deriv (y i) u| ≤ deriv E u) →
      (∀ u ∈ Set.Icc 0 T, 0 ≤ deriv E u) →
      D (lift p T x) (lift p T y) d := by
  obtain ⟨M,hm,h⟩ := ev hy T
  choose C hc eq using fun j : Fin ⌊p⌋₊ => estimate n (j.val+1) hm hT.le
  obtain ⟨e,he,b⟩ := small_common (fun j => d / C j) (fun j => div_pos hd (hc j))
  refine ⟨min e 1,lt_min he one_pos,?_⟩
  intro x E hx hE et a b' j w m I ho
  have me := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) T) hE.continuous.continuousOn
    (hE.differentiable (by simp)).differentiableOn (fun u hu => b' u (interior_subset hu))
  apply (sum_power _ (qone hp j)).trans
  refine (Finset.sum_le_sum fun i _ => (eq j x y E hx hy hE me
    (et.trans (min_le_right _ _)) (fun l u hu => ⟨h l u hu,a l u hu⟩)
    _ _ (I i).property.1 (I i).property.2.1.le (I i).property.2.2 w).2).trans ?_
  rw [← Finset.mul_sum,mul_comm]
  exact (le_div_iff₀ (hc j)).mp ((telescope I ho E me hT.le).trans
    ((et.trans (min_le_left _ _)).trans (b j).le))

open Real (smoothTransition)

abbrev cut (a u : ℝ) := smoothTransition (u / a - 1)
def clock (a u : ℝ) := u * cut a u
def ramp (k : ℕ) (a t u : ℝ) := t * smoothTransition (u / a * (k+1 : ℝ))
def width (T t : ℝ) := T*t/8

lemma scut (a : ℝ) : ContDiff ℝ ∞ (cut a) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const a).sub contDiff_const)

lemma cz {a u : ℝ} (ha : 0 < a) (hu : u ≤ a) : clock a u = 0 := by
  rw [clock,cut,Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one ha).mpr hu)),mul_zero]

lemma co {a u : ℝ} (ha : 0 < a) (hu : 2*a ≤ u) : clock a u = u := by
  have h : 2 ≤ u/a := (le_div_iff₀ ha).mpr hu
  rw [clock,cut,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ u/a-1),mul_one]

lemma mo {a : ℝ} (ha : 0 < a) : Monotone (clock a) := by
  intro x y h
  by_cases hy : y ≤ a
  · rw [cz ha hy,cz ha (h.trans hy)]
  by_cases hx : x ≤ a
  · rw [cz ha hx]
    exact mul_nonneg (ha.le.trans (le_of_not_ge hy)) (Real.smoothTransition.nonneg _)
  exact mul_le_mul h (Real.smoothTransition.monotone
    (sub_le_sub (div_le_div_of_nonneg_right h ha.le) le_rfl))
      (Real.smoothTransition.nonneg _) (ha.le.trans (le_of_not_ge hy))

lemma ro (k : ℕ) {a u : ℝ} (ha : 0 < a) (hu : a ≤ u) (t : ℝ) : ramp k a t u = t := by
  have h := one_le_mul_of_one_le_of_one_le ((one_le_div ha).mpr hu)
    (show 1 ≤ (k : ℝ)+1 by simp)
  rw [ramp, Real.smoothTransition.one_of_one_le h,mul_one]

def active (hT : 0 < T) (k : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : Slot T :=
  let a := width T t
  have ha : 0 < a := by unfold a width; positivity
  have small : 2*a ≤ T := by unfold a width; nlinarith
  have b : a ≤ T := by linarith
  { g := clock a
    h := ramp k a t
    a := a
    ha := ha.le
    atT := b
    sg := contDiff_id.mul (scut a)
    sh := contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.div_const a).mul contDiff_const))
    mg := mo ha
    mh := fun _ _ huv => mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huv ha.le)
        (by positivity))) ht.le
    ga := fun _ _ => cz ha
    gt := co ha small
    h0 := by simp [ramp,Real.smoothTransition.zero]
    ht := (ro k ha b t).trans_le ht'
    flat := by
      intro u hu
      have eq : ramp k a t =ᶠ[𝓝 u] fun _ => t := by
        filter_upwards [lt_mem_nhds hu] with v hv using ro k ha hv.le t
      rw [eq.deriv_eq,deriv_const]
    tail := fun _ h => (ro k ha h t).trans (ro k ha b t).symm }


def idle (hT : 0 < T) : Slot T where
  g := id
  h := fun _ => 0
  a := 0
  ha := le_rfl
  atT := hT.le
  sg := contDiff_id
  sh := contDiff_const
  mg := monotone_id
  mh := monotone_const
  ga := by intro u hu hu'; exact le_antisymm hu' hu
  gt := rfl
  h0 := rfl
  ht := zero_le_one
  flat := by intros; simp
  tail := by intros; rfl

def family (hT : 0 < T) (k : ℕ) (t : ℝ) :=
  if ht : 0 < t then active hT k (min t 1) (lt_min ht one_pos) (min_le_right _ _)
  else idle hT

lemma idle_op (hT : 0 < T) (X : Increments n p T) : (idle hT).op X = X := by
  funext j w I
  exact (idle hT).tail_eq X j w I I.property.1 I.property.2.1

lemma fam_same (hT : 0 < T) (k l : ℕ) (t : ℝ) :
    (family hT k t).g = (family hT l t).g ∧
    (family hT k t).a = (family hT l t).a := by
  unfold family
  split <;> exact ⟨rfl,rfl⟩

def lag (a u : ℝ) := (u - 6*a) * cut (3*a) u

lemma lag_s (a : ℝ) : ContDiff ℝ ∞ (lag a) :=
  (contDiff_id.sub contDiff_const).mul (scut _)

lemma lag_d {a : ℝ} (ha : 0 < a) (u : ℝ) : deriv (lag a) u ≤ 1 := by
  by_cases h : 6*a < u
  · have eq : lag a =ᶠ[𝓝 u] fun v => v - 6*a := by
      filter_upwards [lt_mem_nhds h] with v hv
      have b : 2 ≤ v / (3*a) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      rw [lag,cut,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ v/(3*a)-1),mul_one]
    rw [eq.deriv_eq,((hasDerivAt_id' u).sub_const (6*a)).deriv]
  have m : Monotone (cut (3*a)) := fun _ _ h' => Real.smoothTransition.monotone
    (sub_le_sub (div_le_div_of_nonneg_right h' (by positivity)) le_rfl)
  have hc := ((scut (3*a)).differentiable (by simp) u).hasDerivAt
  rw [show deriv (lag a) u = _ from (((hasDerivAt_id' u).sub_const (6*a)).mul hc).deriv,
    one_mul]
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (le_of_not_gt h)) m.deriv_nonneg)).trans (Real.smoothTransition.le_one _)

lemma lag_z {a u : ℝ} (ha : 0 < a) (hu : u < 3*a) : lag a u = 0 := by
  rw [lag,cut,Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr ((div_le_one (by positivity)).mpr hu.le)),mul_zero]

lemma origin {f : Fin n → ℝ → ℝ} (hf : Sm f) (hn : 0 < n)
    (hp : 1 ≤ p) (hT : 0 < T) (hd : 0 < d) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ k, D ((family hT k t).op (lift p T f)) (lift p T f) d := by
  obtain ⟨M,hm,b⟩ := ev hf T
  obtain ⟨e,he,h⟩ := stable hp hT hf hd
  have lim : Tendsto (fun t => t + M*(12*width T t)) (𝓝 0) (𝓝 0) := by
    simpa [width] using (show Continuous (fun t => t + M*(12*width T t)) by
      unfold width; fun_prop).tendsto 0
  filter_upwards [lim.eventually (gt_mem_nhds he),gt_mem_nhds (zero_lt_one : (0:ℝ)<1)]
    with t ht ht1 k
  unfold family
  split
  next pos =>
    simp only [min_eq_left ht1.le]
    let S := active hT k t pos ht1.le
    let a := width T t
    have ha : 0 < a := by unfold a width; positivity
    have small : 6*a ≤ T := by unfold a width; nlinarith
    let E (u : ℝ) := S.h u + M * (S.g u + u - 2 * lag a u)
    have se : ContDiff ℝ ∞ E := S.sh.add (contDiff_const.mul
      ((S.sg.add contDiff_id).sub (contDiff_const.mul (lag_s a))))
    have leq : lag a T = T - 6*a := by
      have b' : 2 ≤ T / (3*a) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      rw [lag,cut,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ T/(3*a)-1),mul_one]
    have es : E T - E 0 ≤ e := by
      unfold E
      have rt : S.h T = t := ro k ha (by linarith) t
      rw [rt,S.gt,S.h0,S.ga 0 le_rfl S.ha,leq,lag_z ha (by linarith)]
      change t + M * (12*a) < e at ht
      linarith
    have aux (i : Fin n) (u : ℝ) (hu : u ∈ Set.Icc 0 T) :
        |deriv (S.act f i) u - deriv (f i) u| ≤ deriv E u := by
      have dh := (S.sh.differentiable (by simp) u).hasDerivAt
      have dg := (S.sg.differentiable (by simp) u).hasDerivAt
      have dl := ((lag_s a).differentiable (by simp) u).hasDerivAt
      have de : deriv E u = deriv S.h u + M * (deriv S.g u + 1 - 2 * deriv (lag a) u) :=
        (dh.add (((dg.add (hasDerivAt_id' u)).sub (dl.const_mul 2)).const_mul M)).deriv
      have da : deriv (S.act f i) u = deriv (f i) (S.g u) * deriv S.g u + deriv S.h u :=
        ((((hf i).differentiable (by simp) _).hasDerivAt.comp u dg).add dh).deriv
      rw [da,de]
      have dh0 : 0 ≤ deriv S.h u := S.mh.deriv_nonneg
      by_cases hh : 2*a < u
      · have eq : S.g =ᶠ[𝓝 u] fun v => v := by
          filter_upwards [lt_mem_nhds hh] with v hv using co ha hv.le
        rw [eq.deriv_eq, (hasDerivAt_id' u).deriv, eq.eq_of_nhds,mul_one,add_sub_cancel_left,
          abs_of_nonneg dh0]
        exact le_add_of_nonneg_right (mul_nonneg hm (by linarith [lag_d ha u]))
      have eq : lag a =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show u < 3*a by linarith)] with v hv using lag_z ha hv
      rw [eq.deriv_eq,deriv_const]
      have bg := b i (S.g u) ⟨(S.ga _ le_rfl S.ha).symm.trans_le (S.mg hu.1),
        (S.mg hu.2).trans_eq S.gt⟩
      have dg0 : 0 ≤ deriv S.g u := S.mg.deriv_nonneg
      apply (abs_sub _ _).trans
      apply (add_le_add (abs_add_le _ _) le_rfl).trans
      rw [abs_mul,abs_of_nonneg dg0,abs_of_nonneg dh0]
      linarith [mul_le_mul_of_nonneg_right bg dg0,b i u hu]
    change D (S.op _) _ _
    rw [S.op_lift hf]
    exact h _ E (S.smooth hf) se es aux (fun u hu =>
      (abs_nonneg _).trans (aux ⟨0,hn⟩ u hu))
  next =>
    rw [idle_op]
    exact (D.refl _ hp).mono hd.le

lemma motion (hT : 0 < T) (k : ℕ) {f : Fin n → ℝ → ℝ} (hf : Sm f)
    (i : Fin n) (z : ℝ × ℝ) (hz : 0 < z.1) :
    ContinuousAt (fun y : ℝ × ℝ => deriv ((family hT k y.1).act f i) y.2) z := by
  let r (y : ℝ × ℝ) := min y.1 1
  let a (y : ℝ × ℝ) := width T (r y)
  let c (y : ℝ × ℝ) := y.2 / a y - 1
  let b (y : ℝ × ℝ) := y.2 / a y * (k+1 : ℝ)
  let F (y : ℝ × ℝ) :=
    deriv (f i) (y.2 * smoothTransition (c y)) *
      (1 * smoothTransition (c y) + y.2 * (deriv smoothTransition (c y) * (1 / a y))) +
    r y * (deriv smoothTransition (b y) * (1 / a y * (k+1 : ℝ)))
  have ha : a z ≠ 0 := by unfold a width r; positivity
  have cs : Continuous smoothTransition := Real.smoothTransition.continuous
  have ds : Continuous (deriv smoothTransition) :=
    (show ContDiff ℝ ∞ smoothTransition from Real.smoothTransition.contDiff).continuous_deriv
      (by simp)
  have df := (hf i).continuous_deriv (by simp)
  have ca : Continuous a := by unfold a width r; fun_prop
  have cr : Continuous r := by unfold r; fun_prop
  have hc : ContinuousAt c z := by unfold c; fun_prop (disch := assumption)
  have hb : ContinuousAt b z := by unfold b; fun_prop (disch := assumption)
  have cf : ContinuousAt F z := by unfold F; fun_prop (disch := assumption)
  apply cf.congr
  filter_upwards [continuous_fst.continuousAt (x := z) |>.eventually (lt_mem_nhds hz)] with y hy
  simp only [family,dif_pos (show 0 < y.1 from hy)]
  have tr (v : ℝ) := ((show ContDiff ℝ ∞ smoothTransition from
    Real.smoothTransition.contDiff).differentiable (by simp) v).hasDerivAt
  have u := hasDerivAt_id' y.2
  have q := u.div_const (a y)
  have dg := u.mul ((tr (c y)).comp y.2 (q.sub_const 1))
  have dh := ((tr (b y)).comp y.2 (q.mul_const (k+1 : ℝ))).const_mul (r y)
  exact ((((hf i).differentiable (by simp) _).hasDerivAt.comp y.2 dg).add dh).deriv.symm

lemma positive (hT : 0 < T) (hp : 1 ≤ p) (k : ℕ) {f : Fin n → ℝ → ℝ} (hf : Sm f)
    {t : ℝ} (ht : 0 < t) (hd : 0 < d) :
    ∀ᶠ u in 𝓝 t, D ((family hT k u).op (lift p T f)) ((family hT k t).op (lift p T f)) d := by
  let x (u : ℝ) := (family hT k u).act f
  have hx (u : ℝ) : Sm (x u) := (family hT k u).smooth hf
  obtain ⟨e,he,h⟩ := stable hp hT (hx t) hd
  let b := e/T
  have hb : 0 < b := div_pos he hT
  have small (i : Fin n) : ∀ᶠ u in 𝓝 t, ∀ v ∈ Set.Icc 0 T,
      |deriv (x u i) v - deriv (x t i) v| ≤ b := by
    let U := {z : ℝ × ℝ | 0 < z.1 ∧ |deriv (x z.1 i) z.2 - deriv (x t i) z.2| < b}
    have op : IsOpen U := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      have c : ContinuousAt (fun y : ℝ × ℝ =>
          |deriv (x y.1 i) y.2 - deriv (x t i) y.2|) z :=
        ((motion hT k hf i z hz.1).sub ((((hx t i).continuous_deriv
          (by simp)).comp continuous_snd).continuousAt)).abs
      exact inter_mem (continuous_fst.continuousAt (x := z) |>.eventually (lt_mem_nhds hz.1))
        (c.eventually (gt_mem_nhds hz.2))
    have sub : ({t} : Set ℝ) ×ˢ Set.Icc 0 T ⊆ U := by
      rintro ⟨u,v⟩ ⟨hu,_⟩
      change u = t at hu
      subst u
      exact ⟨ht,by simpa using hb⟩
    obtain ⟨V,W,ov,_,tv,sw,s⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc op sub
    filter_upwards [ov.mem_nhds (tv (Set.mem_singleton t))] with u hu v hv
    exact (s (show (u,v) ∈ V ×ˢ W from ⟨hu,sw hv⟩)).2.le
  filter_upwards [eventually_all.mpr small] with u hu
  rw [Slot.op_lift _ hf,Slot.op_lift _ hf]
  have de (v : ℝ) : deriv (fun s => b*s) v = b := by
    simp
  exact h (x u) (fun s => b*s) (hx u) (contDiff_const.mul contDiff_id)
    (by simp [b,div_mul_cancel₀ _ hT.ne']) (fun i v hv => by rw [de];exact hu i v hv)
    (fun v _ => (de v).symm ▸ hb.le)

lemma smooth_move (hn : 0 < n) (hT : 0 < T) (hp : 1 ≤ p) (l : ℕ)
    {f : Fin n → ℝ → ℝ} (hf : Sm f) (t : ℝ) (hd : 0 < d) :
    ∀ᶠ u in 𝓝 t, ∀ k, t = 0 ∨ k = l →
      D ((family hT k u).op (lift p T f)) ((family hT l t).op (lift p T f)) d := by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · filter_upwards [gt_mem_nhds ht] with u hu k _
    simp only [family,dif_neg ht.not_gt,dif_neg hu.not_gt]
    exact (D.refl _ hp).mono hd.le
  · filter_upwards [origin hf hn hp hT hd] with u hu k _
    rw [show family hT l 0 = idle hT by simp [family],idle_op]
    exact hu k
  · filter_upwards [positive hT hp l hf ht hd] with u hu k hk
    rwa [hk.resolve_left ht.ne']

def insertG (hp : 1 ≤ p) (hT : 0 < T) (k : ℕ) (z : Geometric n p T × ℝ) :=
  (family hT k z.2).mapG hp z.1

lemma atzero (hp : 1 ≤ p) (hT : 0 < T) (k : ℕ) (x : Geometric n p T) :
    insertG hp hT k (x,0) = x := by
  apply Subtype.ext
  change (family hT k 0).op x.val = _
  simp [family,idle_op]

lemma moving (hn : 0 < n) (hp : 1 ≤ p) (hT : 0 < T) (l : ℕ)
    (x : Geometric n p T) (t : ℝ) (hd : 0 < d) :
    ∀ᶠ z : Geometric n p T × ℝ in 𝓝 (x,t), ∀ k, t = 0 ∨ k = l →
      D (insertG hp hT l (x,t)).val (insertG hp hT k z).val d := by
  let C := 1 + (⌊p⌋₊ : ℝ)
  have hc : 0 < C := by unfold C; positivity
  let e := d/4/C
  have he : 0 < e := by unfold e; positivity
  have eq : e + (⌊p⌋₊ : ℝ)*e = d/4 := by rw [← one_add_mul]; exact mul_div_cancel₀ _ hc.ne'
  obtain ⟨f,hf,h⟩ := approx hp x he
  filter_upwards [(ball hp x he).prod_nhds (smooth_move hn hT hp l hf t (show 0 < d/4 by positivity))] with z hz k hk
  have a := (family hT l t).bound hp he.le h
  have b := (family hT k z.2).bound hp he.le h.symm
  have c := (family hT k z.2).bound hp he.le hz.1
  exact (((a.trans (hz.2 k hk).symm hp).trans b hp).trans c hp).mono (by linarith only [eq])

def back (hp : 1 ≤ p) (hT : 0 < T) (z : Geometric n p T × ℝ) : Geometric n p T :=
  if h : ∃ y : Geometric n p T, ∃ k, insertG hp hT k (y,z.2) = z.1 then h.choose else z.1

lemma back_spec (hp : 1 ≤ p) (hT : 0 < T) (z : Geometric n p T × ℝ) :
    back hp hT z = z.1 ∨ ∃ k, insertG hp hT k (back hp hT z,z.2) = z.1 := by
  unfold back
  split
  next h => exact Or.inr h.choose_spec
  next => exact Or.inl rfl

lemma undo (hp : 1 ≤ p) (hT : 0 < T) (x : Geometric n p T) (t : ℝ) (k : ℕ) :
    back hp hT (insertG hp hT k (x,t),t) = x := by
  let z := (insertG hp hT k (x,t),t)
  have h : ∃ y : Geometric n p T, ∃ l, insertG hp hT l (y,z.2) = z.1 := ⟨x,k,rfl⟩
  change back hp hT z = _
  rw [back,dif_pos h]
  obtain ⟨l,hl⟩ := h.choose_spec
  obtain ⟨hg,ha⟩ := fam_same hT l k t
  have a : D h.choose.val x.val 0 := (family hT l t).recover (family hT k t) hg ha (by
    change D (insertG hp hT l (h.choose,z.2)).val z.1.val 0
    rw [hl]; exact D.refl _ hp)
  apply Subtype.ext
  funext j w I
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (a.point hp j w I))

lemma back_cont (hn : 0 < n) (hp : 1 ≤ p) (hT : 0 < T) (x : Geometric n p T) :
    ContinuousAt (back hp hT) (x,0) ∧ back hp hT (x,0) = x := by
  have eq := undo hp hT x 0 0
  rw [atzero] at eq
  refine ⟨?_,eq⟩
  rw [ContinuousAt,eq]
  apply tendsto_def.mpr
  intro V hv
  obtain ⟨d,hd,a⟩ := basis hp x V hv
  have m := moving hn hp hT 0 x 0 (half_pos hd)
  rw [atzero] at m
  have cst : Tendsto (fun z : Geometric n p T × ℝ => (x,z.2)) (𝓝 (x,0)) (𝓝 (x,0)) :=
    tendsto_const_nhds.prodMk_nhds continuous_snd.continuousAt
  filter_upwards [cst.eventually m,(ball hp x (half_pos hd)).prod_nhds
    (Eventually.of_forall (fun _ : ℝ => True.intro) : ∀ᶠ _ in 𝓝 (0 : ℝ), True)] with z hz h
  apply a
  rcases back_spec hp hT z with he|⟨k,hk⟩
  · rw [he]
    exact h.1.mono (half_lt_self hd).le
  · have b := ((hz k (Or.inl rfl)).symm.trans h.1 hp).mono (le_of_eq (add_halves d))
    have c : D (insertG hp hT k (x,z.2)).val z.1.val d := b
    rw [← hk] at c
    exact (family hT k z.2).recover _ rfl rfl c

lemma marker (hn : 0 < n) (hp : 1 ≤ p) (hT : 0 < T) (hfloor : 0 < ⌊p⌋₊)
    (k : ℕ) (x : Geometric n p T) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ I : Segment T, I.val.1 = 0 ∧ I.val.2 ≤ T / (↑k + 1) ∧
      (insertG hp hT k (x,t)).val ⟨0,hfloor⟩ (fun _ => ⟨0,hn⟩) I = t := by
  let a := width T t
  have ha : 0 < a := by unfold a width; positivity
  have haT : a ≤ T := by unfold a width; nlinarith
  let u := a / ((k:ℝ)+1)
  have hu : 0 < u := by unfold u; positivity
  have hua : u ≤ a := div_le_self ha.le (by simp)
  let I : Segment T := ⟨(0,u),le_rfl,hu,hua.trans haT⟩
  refine ⟨I,rfl,div_le_div_of_nonneg_right haT (by positivity),?_⟩
  change (family hT k t).op _ _ _ I = t
  simp only [family,dif_pos ht,min_eq_left ht1.le]
  let S := active hT k t ht ht1.le
  have g0 := S.ga 0 le_rfl S.ha
  have gu : S.g u = 0 := S.ga u hu.le hua
  have rh : S.h u = t := by
    change ramp k a t u = _
    have e : u / a * (k+1 : ℝ) = 1 := by
      unfold u
      have h : (k:ℝ)+1 ≠ 0 := by positivity
      field_simp
    rw [ramp,e, Real.smoothTransition.one,mul_one]
  change mix (0+1) (S.h u - S.h 0) (get x.val (S.g 0) (S.g u)
    (extendW (k := 0) (fun _ => ⟨0,hn⟩))) = t
  rw [g0,gu,rh,S.h0]
  simp [mix,Finset.sum_range_succ,get,P]

lemma solve : H3 := by
  intro n p T hn hp' hT G top
  have hp : 1 ≤ p := by linarith
  have hfloor : 0 < ⌊p⌋₊ := Nat.floor_pos.mpr hp
  have cont (k : ℕ) : Continuous (insertG (n := n) hp hT k) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x,t⟩
    apply tendsto_def.mpr
    intro V hv
    obtain ⟨d,hd,a⟩ := basis hp _ V hv
    filter_upwards [moving hn hp hT k x t hd] with z hz using a _ (hz k (Or.inr rfl))
  refine ⟨⟨0,hfloor⟩,fun _ => ⟨0,hn⟩,fun k => ⟨_,cont k⟩,back hp hT,rfl,?_,
    back_cont hn hp hT,fun k x t ht ht' => ⟨undo hp hT x t k,marker hn hp hT hfloor k x t ht ht'⟩⟩
  intro x V hv
  obtain ⟨d,hd,a⟩ := basis hp x V hv
  have h := moving hn hp hT 0 x 0 hd
  rw [atzero] at h
  filter_upwards [h] with z hz k using a _ (hz k (Or.inl rfl))

end Prefix
end

theorem OMA.solution : OMA.R_mo_337031_c2_R2.H3 := Prefix.solve
