import OMAStatements.S_mo_198982_c2
import Mathlib

-- Problem: Periodic configurations of rule 90
-- Credit: @TopoCatBundle
-- Source: https://mathoverflow.net/questions/198982
-- The parity characterization is due to Ville Salo. Andrew Penland observed
-- non-closedness. We prove the sofic obstruction by splicing two labeled paths.
-- Corrected statement by @yhay81.

open OMA.S_mo_198982_c2 Function Finset

namespace Rule90

private abbrev Config := ℤ → Bool

private lemma repeat_pair {α : Type} [Finite α] (f : ℕ → α) :
    ∃ i j : ℕ, i < j ∧ f i = f j := by
  obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨i,j,h,e⟩
  · exact ⟨j,i,h,e.symm⟩

/-- The columns of the space-time diagram satisfy an invertible two-column recurrence. -/
private lemma spatial {w : Config} (hw : w ∈ periodic) :
    ∃ p : ℕ, 0 < p ∧ Periodic w (p : ℤ) := by
  obtain ⟨n, hn, hw⟩ := hw
  let col (i : ℤ) (t : Fin n) := rule90^[t.val] w i
  obtain ⟨x,y,hxy,e⟩ := repeat_pair (fun i : ℕ => (col i, col (i+1)))
  let p := y - x
  have py : (x : ℤ) + p = y := by dsimp [p]; omega
  have start : col (x+p : ℤ) = col x ∧ col (x+1+p : ℤ) = col (x+1) := by
    rw [py, show (x+1+p : ℤ) = y+1 by omega]
    exact ⟨(congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
  let same (i : ℤ) := col (i+p) = col i
  have neighbors (i : ℤ) (hi : same i) : same (i-1) ↔ same (i+1) := by
    have step (t : Fin n) :
        xor (col (i-1+p) t) (col (i+1+p) t) = xor (col (i-1) t) (col (i+1) t) := by
      have aux : rule90^[t.val+1] w (i+p) = rule90^[t.val+1] w i := by
        by_cases ht : t.val+1 < n
        · exact congrFun hi ⟨_,ht⟩
        · rw [show t.val+1 = n by omega, hw]
          exact congrFun hi ⟨0,hn⟩
      rw [iterate_succ_apply'] at aux
      unfold rule90 at aux
      rwa [show i-1+p = i+p-1 by omega, show i+1+p = i+p+1 by omega]
    constructor
    · intro a
      funext t
      have s := step t
      rw [show col (i-1+p) = col (i-1) from a] at s
      exact Bool.xor_right_inj.mp s
    · intro b
      funext t
      have s := step t
      rw [show col (i+1+p) = col (i+1) from b] at s
      exact Bool.xor_left_inj.mp s
  have both (k : ℕ) :
      (same (x+k : ℤ) ∧ same (x+k+1 : ℤ)) ∧
      (same (x-k : ℤ) ∧ same (x-k+1 : ℤ)) := by
    induction k with
    | zero => simpa [same] using And.intro start start
    | succ k ih =>
      have a := (neighbors (x+k+1 : ℤ) ih.1.2).mp (by simpa using ih.1.1)
      have b := (neighbors (x-k : ℤ) ih.2.1).mpr ih.2.2
      push_cast
      rw [← add_assoc, ← sub_sub, sub_add_cancel]
      exact ⟨⟨ih.1.2,a⟩,b,ih.2.1⟩
  refine ⟨p, by dsimp [p]; omega, fun i => ?_⟩
  have H : same i := by
    rcases le_total (x : ℤ) i with h | h
    · simpa only [show (x+((i-x).toNat : ℤ) : ℤ) = i by omega] using
        (both (i-x).toNat).1.1
    · simpa only [show (x-((x-i).toNat : ℤ) : ℤ) = i by omega] using
        (both (x-i).toNat).2.1
  exact congrFun H ⟨0, hn⟩

private lemma reduce_mod {α : Type} {f : ℤ → α} {d : ℤ}
    (h : Periodic f d) (i : ℤ) : f (i % d) = f i := by
  rw [Int.emod_def, mul_comm]
  simpa using (h.int_mul (i / d)).sub_eq i

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma bit_xor (x y : Bool) : bit (xor x y) = bit x + bit y := by
  cases x <;> cases y <;> decide

private lemma bit_eq {x y : Bool} (h : bit x = bit y) : x = y := by
  cases x <;> cases y <;> revert h <;> decide

private lemma twice (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private def weight (t : ℤ) (m : ℕ) (w : Config) (i : ℤ) :=
  ∑ j ∈ range m, bit (w (i+t*j))

private lemma shift {t : ℤ} {m : ℕ} {w : Config}
    (hp : Periodic w (t*m)) : Periodic (weight t m w) t := by
  intro i
  let f (j : ℕ) := bit (w (i+t*j))
  have a := (sum_range_succ' f m).symm.trans (sum_range_succ f m)
  have e : f m = f 0 := by simp [f, hp i]
  rw [e] at a
  have b := add_right_cancel a
  change _ = ∑ j ∈ range m, f j
  rw [← b]
  refine sum_congr rfl (fun j _ => ?_)
  dsimp [f]
  rw [mul_add, mul_one]
  congr 2
  ring

private def Good (t : ℤ) (m : ℕ) (w : Config) :=
  Periodic w (t*m) ∧ ∀ i, weight t m w i = 0

private lemma keep_period {w : Config} {d : ℤ} (hp : Periodic w d) (k : ℕ) :
    Periodic (rule90^[k] w) d := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    intro i
    rw [iterate_succ_apply']
    change xor (rule90^[k] w (i+d-1)) (rule90^[k] w (i+d+1)) =
      xor (rule90^[k] w (i-1)) (rule90^[k] w (i+1))
    rw [show i+d-1 = i-1+d by omega, show i+d+1 = i+1+d by omega, ih _, ih _]

private lemma keep_good {w : Config} {t : ℤ} {m : ℕ}
    (h : Good t m w) : Good t m (rule90 w) := by
  refine ⟨keep_period h.1 1, fun i => ?_⟩
  unfold weight rule90
  simp_rw [bit_xor]
  rw [sum_add_distrib]
  have E : ∀ z : ℤ, i+z-1 = i-1+z := by intros; omega
  have F : ∀ z : ℤ, i+z+1 = i+1+z := by intros; omega
  simp_rw [E, F]
  exact (congrArg₂ (· + ·) (h.2 (i-1)) (h.2 (i+1))).trans (zero_add _)

/-- On the even-weight subspace, the otherwise nontrivial kernel disappears. -/
private lemma cancel {w v : Config} {t : ℤ} {m : ℕ} (hm : Odd m)
    (hw : Good t m w) (hv : Good t m v) (H : rule90 w = rule90 v) : w = v := by
  let D (i : ℤ) := bit (w i) + bit (v i)
  have hD : Periodic D 2 := by
    intro i
    have e := congrFun H (i+1)
    unfold rule90 at e
    rw [add_sub_cancel_right, show i+1+1 = i+2 by omega] at e
    dsimp [D]
    have G : ∀ a b c d : Bool, xor a b = xor c d → bit b + bit d = bit a + bit c := by
      decide
    exact G _ _ _ _ e
  have hT : Periodic D t := by
    intro i
    obtain ⟨k,hk⟩ := hm
    have a : D (i+t*m) = D i := by simp only [D, hw.1 i, hv.1 i]
    rw [show i+t*m = i+t + ((t*k:ℤ):ℤ)*2 by rw [hk]; push_cast; ring] at a
    simpa using ((hD.int_mul (t*k)) (i+t)).symm.trans a
  have hm1 : (m : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := hm
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  funext i
  apply bit_eq
  have zero : ∑ j ∈ range m, D (i+t*j) = 0 := by
    unfold D
    rw [sum_add_distrib]
    exact (congrArg₂ (· + ·) (hw.2 i) (hv.2 i)).trans (zero_add _)
  have dc : ∀ j : ℕ, D (i+t*j) = D i := by
    intro j
    rw [mul_comm]
    exact hT.nat_mul j i
  simp only [dc, sum_const, card_range, nsmul_eq_mul, hm1, one_mul] at zero
  exact add_right_cancel (show bit (w i) + bit (v i) = bit (v i) + bit (v i) from
    zero.trans (twice _).symm)

private lemma spatial_inj {p : ℕ} (hp : 0 < p) {u v : Config}
    (hu : Periodic u (p : ℤ)) (hv : Periodic v (p : ℤ))
    (e : ∀ i : Fin p, u i = v i) : u = v := by
  funext i
  rw [← reduce_mod hu i, ← reduce_mod hv i]
  have ha := Int.emod_nonneg i (show (p : ℤ) ≠ 0 by omega)
  have hb := Int.emod_lt_of_pos i (show (0:ℤ) < p by omega)
  simpa only [Int.toNat_of_nonneg ha] using e ⟨(i%p).toNat, by omega⟩

private lemma temporal {w : Config} {t : ℤ} {m : ℕ} (ht : 0 < t)
    (hm : Odd m) (hw : Good t m w) : w ∈ periodic := by
  let p := (t*m).toNat
  have hmp : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
  have pp : 0 < t*m := by positivity
  have pe : (p : ℤ) = t*m := Int.toNat_of_nonneg pp.le
  have all (i : ℕ) : Good t m (rule90^[i] w) := by
    induction i with
    | zero => exact hw
    | succ i ih => rw [iterate_succ_apply']; exact keep_good ih
  have inj (i : ℕ) {u v : Config} (hu : Good t m u) (hv : Good t m v)
      (h : rule90^[i] u = rule90^[i] v) : u = v := by
    induction i generalizing u v with
    | zero => exact h
    | succ i ih =>
      rw [iterate_succ_apply, iterate_succ_apply] at h
      exact cancel hm hu hv (ih (keep_good hu) (keep_good hv) h)
  obtain ⟨i,j,hij,eq⟩ := repeat_pair (fun k : ℕ => fun x : Fin p => rule90^[k] w x)
  have E : rule90^[i] w = rule90^[j] w :=
    spatial_inj (show 0 < p by omega) (by rw [pe]; exact (all i).1)
      (by rw [pe]; exact (all j).1) (congrFun eq)
  refine ⟨j-i, by omega, inj i (all _) hw ?_⟩
  rw [← iterate_add_apply, Nat.add_sub_of_le hij.le, E]

/-- Powers of two reduce to the two outermost cells of the light cone. -/
private lemma dyadic (h : ℕ) (w : Config) (i : ℤ) :
    rule90^[2^h] w i = xor (w (i-2^h)) (w (i+2^h)) := by
  induction h generalizing i w with
  | zero => simp [rule90]
  | succ h ih =>
    rw [pow_succ, mul_two, iterate_add_apply, ih, ih, ih, pow_succ, mul_two]
    rw [sub_add_cancel, add_sub_cancel_right, ← sub_sub, ← add_assoc]
    generalize w (i - 2^h - 2^h) = a
    generalize w i = b
    generalize w (i + 2^h + 2^h) = c
    cases a <;> cases b <;> cases c <;> decide

private lemma dyadic_good {m : ℕ} (h : ℕ) {w : Config}
    (hp : Periodic w ((2:ℤ)^h*m)) : Good (2^h) m (rule90^[2^h] w) := by
  refine ⟨keep_period hp _, fun i => ?_⟩
  unfold weight
  simp_rw [dyadic, bit_xor]
  rw [sum_add_distrib]
  have E : ∀ z : ℤ, i+z-2^h = i-2^h+z := by intros; omega
  have F : ∀ z : ℤ, i+z+2^h = i+2^h+z := by intros; omega
  simp_rw [E, F]
  change weight _ _ _ (i-2^h) + weight _ _ _ (i+2^h) = 0
  rw [(shift hp).sub_eq i, shift hp i, twice]

private lemma good_iff (w : Config) :
    w ∈ periodic ↔ ∃ h m : ℕ, Odd m ∧ Good (2^h) m w := by
  constructor
  · intro hw
    obtain ⟨N,hN,P⟩ := spatial hw
    obtain ⟨h,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hN.ne'
    push_cast at P
    obtain ⟨n,hn,H⟩ := hw
    let k := 2^h*n - 2^h
    have nk : 2^h + k = 2^h * n := Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hn)
    have he : rule90^[2^h] (rule90^[k] w) = w := by
      rw [← iterate_add_apply, nk, mul_comm, iterate_mul]
      exact iterate_fixed H _
    refine ⟨h,m,hm,?_⟩
    exact he ▸ dyadic_good h (keep_period P k)
  · rintro ⟨h,m,hm,hg⟩
    exact temporal (by positivity) hm hg

private lemma weight_iff {w : Config} {t : ℕ} {m : ℕ} (ht : 0 < t)
    (hp : Periodic w ((t:ℤ)*m)) :
    (∀ i, weight t m w i = 0) ↔ ∀ r : ℕ, r < t →
      Even ((range m).filter fun j : ℕ => w (r+(t:ℤ)*j) = true).card := by
  have A (r : ℕ) : weight t m w r = 0 ↔
      Even ((range m).filter fun j : ℕ => w (r+(t:ℤ)*j) = true).card := by
    unfold weight bit
    rw [sum_boole, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  constructor
  · exact fun h r _ => (A r).mp (h _)
  · intro h i
    have ha := Int.emod_nonneg i (show (t : ℤ) ≠ 0 by omega)
    have hb := Int.emod_lt_of_pos i (show (0:ℤ) < t by omega)
    rw [← reduce_mod (shift hp) i]
    simpa only [Int.toNat_of_nonneg ha] using
      (A (i%t).toNat).mpr (h _ (by omega))

/-- A periodic configuration is determined by either half of the line. -/
private lemma half_eq {u v : Config} (hu : u ∈ periodic) (hv : v ∈ periodic)
    (H : (∀ i, i < 0 → u i = v i) ∨ (∀ i, 0 ≤ i → u i = v i)) : u = v := by
  obtain ⟨p,hp,A⟩ := spatial hu
  obtain ⟨q,hq,B⟩ := spatial hv
  funext i
  let k := i.natAbs + 1
  have U := A.nat_mul (k*q)
  have V := B.nat_mul (k*p)
  have e : ((k*p:ℕ):ℤ)*q = ((k*q:ℕ):ℤ)*p := by push_cast; ring
  rw [e] at V
  have hbig : k ≤ k*q*p :=
    (Nat.le_mul_of_pos_right _ hq).trans (Nat.le_mul_of_pos_right _ hp)
  have hbig' : (k : ℤ) ≤ ((k*q:ℕ):ℤ)*p := by exact_mod_cast hbig
  dsimp [k] at hbig'
  rcases H with l | r
  · rw [← U.sub_eq i, ← V.sub_eq i]
    exact l _ (by omega)
  · rw [← U i, ← V i]
    exact r _ (by omega)

private def lengths (k : ℕ) := 4*k+5

private def comb (k : ℕ) : Config := fun i => decide (i % (lengths k : ℤ) = 0)

private lemma sample (k : ℕ) : rule90 (comb k) ∈ periodic := by
  have h : Periodic (comb k) ((2 : ℤ)^0*lengths k) := by
    intro i
    simp [comb]
  exact temporal (show (0 : ℤ) < 2^0 by decide)
    (show Odd (lengths k) from ⟨2*k+2, by unfold lengths; omega⟩)
    (dyadic_good 0 h)

private lemma sample_ne {k j : ℕ} (h : k < j) :
    rule90 (comb k) ≠ rule90 (comb j) := by
  intro e
  have a := congrFun e ((lengths k:ℤ)+1)
  have hb : (0 : ℤ) < lengths k := by unfold lengths; omega
  have hc : (lengths k:ℤ)+2 < lengths j := by unfold lengths; omega
  have ea : ((lengths k:ℤ)+2) % lengths k = 2 := by
    rw [add_comm, Int.add_emod_right, Int.emod_eq_of_lt (by decide) (by unfold lengths; omega)]
  have eb : ((lengths k:ℤ)+2) % lengths j = lengths k+2 :=
    Int.emod_eq_of_lt (by omega) hc
  have ec : (lengths k:ℤ) % lengths j = lengths k :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp [rule90, comb, show (lengths k:ℤ)+1+1 = lengths k+2 by omega,
    ea, eb, ec, show (lengths k:ℤ)+2 ≠ 0 by omega] at a
  omega

/-- In a finite presentation two distinct periodic words use the same state at
the origin. Splicing their paths contradicts determination by either half. -/
private lemma nonsofic : ¬ IsSofic periodic := by
  rintro ⟨Q, hQ, E, h⟩
  have path (k : ℕ) : ∃ q : ℤ → Q, ∀ i, E (q i) (rule90 (comb k) i) (q (i+1)) := by
    have a := sample k
    rw [h] at a
    exact a
  choose q hq using path
  obtain ⟨k,j,hkj,e⟩ := repeat_pair (fun i : ℕ => q i 0)
  let w : Config := fun i => if i < 0 then rule90 (comb k) i else rule90 (comb j) i
  have hw : w ∈ periodic := by
    rw [h]
    refine ⟨fun i => if i < 0 then q k i else q j i, fun i => ?_⟩
    rcases lt_trichotomy i (-1) with l | rfl | r
    · simpa only [w, if_pos (show i < 0 by omega), if_pos (show i+1 < 0 by omega)]
        using hq k i
    · simpa [w, e] using hq k (-1)
    · simpa only [w, if_neg (show ¬ i < 0 by omega), if_neg (show ¬ i+1 < 0 by omega)]
        using hq j i
  have a := half_eq hw (sample k) (.inl (fun i hi => if_pos hi))
  have b := half_eq hw (sample j) (.inr (fun i hi => if_neg hi.not_gt))
  exact sample_ne hkj (a.symm.trans b)

end Rule90

open Rule90

theorem OMA.solution : type_of% @OMA.S_mo_198982_c2.main := by
  refine ⟨nonsofic, ?_⟩
  ext w
  rw [good_iff]
  constructor
  · rintro ⟨h,m,hm,hp,hw⟩
    refine ⟨h,m,hm,hp,?_⟩
    have e := weight_iff (w := w) (m := m) (show 0 < 2^h by positivity)
      (by push_cast; exact hp)
    push_cast at e
    exact e.mp hw
  · rintro ⟨h,m,hm,hp,hw⟩
    refine ⟨h,m,hm,hp,?_⟩
    have e := weight_iff (w := w) (m := m) (show 0 < 2^h by positivity)
      (by push_cast; exact hp)
    push_cast at e
    exact e.mpr hw

