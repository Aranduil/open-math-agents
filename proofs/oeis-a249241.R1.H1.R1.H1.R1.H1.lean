import OMAReductions.R_oeis_a249241_R1_H1_R1_H1_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Primorial

open OMA.S_oeis_a249241

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private def smallPrimeBool (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 529) &&
    smallPrimes.all (fun d => (n == d) || (n % d != 0))

private lemma prime_of_smallPrimeBool {n : ℕ} (h : smallPrimeBool n = true) : n.Prime := by
  unfold smallPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  by_contra hnot
  set d := n.minFac
  have hdp : d.Prime := Nat.minFac_prime (by omega)
  have hdn : d ∣ n := Nat.minFac_dvd n
  have hsq : d * d ≤ n := by simpa [sq, d] using Nat.minFac_sq_le_self (by omega) hnot
  have hd2 : 2 ≤ d := hdp.two_le
  have hd_lt_n : d < n := by nlinarith
  have hd_lt_23 : d < 23 := by nlinarith
  have hmem : d ∈ (Finset.range 23).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt_23, hdp⟩
  have hset : (Finset.range 23).filter Nat.Prime =
      ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by decide
  rw [hset] at hmem
  have hd_list : d ∈ smallPrimes := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false]
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hall d hd_list with heq | hmod
  · exact Nat.lt_irrefl _ (heq ▸ hd_lt_n)
  · exact hmod (Nat.mod_eq_zero_of_dvd hdn)

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, b, e, m =>
    if e = 0 then 1
    else
      let h := powModAux fuel b (e / 2) m
      let s := (h * h) % m
      if e % 2 = 0 then s else (s * (b % m)) % m

private lemma powModAux_eq (fuel b e m : ℕ) (hm : 1 < m) (he : e < 2 ^ fuel) :
    powModAux fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst this
    simp [powModAux, Nat.mod_eq_of_lt hm]
  | succ fuel ih =>
    unfold powModAux
    dsimp only
    split_ifs with he0 heven
    · subst he0
      simp [Nat.mod_eq_of_lt hm]
    · have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hhalf]
      have hsq : ((b ^ (e / 2) % m) * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      rw [hsq, show 2 * (e / 2) = e by omega]
    · have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      rw [ih (e / 2) hhalf]
      have hsq : ((b ^ (e / 2) % m) * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = 2 * (e / 2) by omega]
      rw [hsq, ← Nat.mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private def powDAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, _, _ => (1, 0)
  | fuel + 1, D, bx, by_, e, m =>
    if e = 0 then (1, 0)
    else
      let h := powDAux fuel D bx by_ (e / 2) m
      let sx := (h.1 * h.1 + D * (h.2 * h.2)) % m
      let sy := (2 * h.1 * h.2) % m
      if e % 2 = 0 then (sx, sy)
      else ((sx * bx + D * (sy * by_)) % m, (sx * by_ + sy * bx) % m)

private structure Quad (p D : ℕ) where
  x : ZMod p
  y : ZMod p

private lemma Quad.ext {p D : ℕ} {a b : Quad p D} (hx : a.x = b.x) (hy : a.y = b.y) : a = b := by
  cases a; cases b; cases hx; cases hy; rfl

private instance (p D : ℕ) : Zero (Quad p D) := ⟨⟨0, 0⟩⟩
private instance (p D : ℕ) : One (Quad p D) := ⟨⟨1, 0⟩⟩
private instance (p D : ℕ) : Add (Quad p D) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
private instance (p D : ℕ) : Neg (Quad p D) := ⟨fun a => ⟨-a.x, -a.y⟩⟩
private instance (p D : ℕ) : Mul (Quad p D) :=
  ⟨fun a b => ⟨a.x * b.x + (D : ZMod p) * a.y * b.y, a.x * b.y + a.y * b.x⟩⟩
private instance (p D : ℕ) : NatCast (Quad p D) := ⟨fun n => ⟨(n : ZMod p), 0⟩⟩
private instance (p D : ℕ) : IntCast (Quad p D) := ⟨fun n => ⟨(n : ZMod p), 0⟩⟩

@[simp] private lemma quad_zero_x (p D : ℕ) : (0 : Quad p D).x = 0 := rfl
@[simp] private lemma quad_zero_y (p D : ℕ) : (0 : Quad p D).y = 0 := rfl
@[simp] private lemma quad_one_x (p D : ℕ) : (1 : Quad p D).x = 1 := rfl
@[simp] private lemma quad_one_y (p D : ℕ) : (1 : Quad p D).y = 0 := rfl
@[simp] private lemma quad_add_x (p D : ℕ) (a b : Quad p D) : (a + b).x = a.x + b.x := rfl
@[simp] private lemma quad_add_y (p D : ℕ) (a b : Quad p D) : (a + b).y = a.y + b.y := rfl
@[simp] private lemma quad_neg_x (p D : ℕ) (a : Quad p D) : (-a).x = -a.x := rfl
@[simp] private lemma quad_neg_y (p D : ℕ) (a : Quad p D) : (-a).y = -a.y := rfl
@[simp] private lemma quad_mul_x (p D : ℕ) (a b : Quad p D) :
    (a * b).x = a.x * b.x + (D : ZMod p) * a.y * b.y := rfl
@[simp] private lemma quad_mul_y (p D : ℕ) (a b : Quad p D) :
    (a * b).y = a.x * b.y + a.y * b.x := rfl
@[simp] private lemma quad_natCast_x (p D n : ℕ) : ((n : Quad p D)).x = (n : ZMod p) := rfl
@[simp] private lemma quad_natCast_y (p D n : ℕ) : ((n : Quad p D)).y = 0 := rfl
@[simp] private lemma quad_intCast_x (p D : ℕ) (n : ℤ) : ((n : Quad p D)).x = (n : ZMod p) := rfl
@[simp] private lemma quad_intCast_y (p D : ℕ) (n : ℤ) : ((n : Quad p D)).y = 0 := rfl

private instance (p D : ℕ) : CommRing (Quad p D) where
  add_assoc a b c := by apply Quad.ext <;> simp <;> ring
  zero_add a := by apply Quad.ext <;> simp
  add_zero a := by apply Quad.ext <;> simp
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by apply Quad.ext <;> simp
  add_comm a b := by apply Quad.ext <;> simp <;> ring
  left_distrib a b c := by apply Quad.ext <;> simp <;> ring
  right_distrib a b c := by apply Quad.ext <;> simp <;> ring
  zero_mul a := by apply Quad.ext <;> simp
  mul_zero a := by apply Quad.ext <;> simp
  mul_assoc a b c := by apply Quad.ext <;> simp <;> ring
  one_mul a := by apply Quad.ext <;> simp
  mul_one a := by apply Quad.ext <;> simp
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_comm a b := by apply Quad.ext <;> simp <;> ring
  natCast_zero := by apply Quad.ext <;> simp
  natCast_succ n := by apply Quad.ext <;> simp
  intCast_ofNat n := by apply Quad.ext <;> simp
  intCast_negSucc n := by apply Quad.ext <;> simp

private lemma quad_fst_pow (p D : ℕ) (a : ZMod p) : ∀ n : ℕ, (⟨a, 0⟩ : Quad p D) ^ n = ⟨a ^ n, 0⟩
  | 0 => by apply Quad.ext <;> simp
  | n + 1 => by
    rw [pow_succ, quad_fst_pow p D a n]
    apply Quad.ext <;> simp [pow_succ]

private lemma zmod_cast_mod_of_dvd {p m : ℕ} (hpm : p ∣ m) (z : ℕ) :
    ((z % m : ℕ) : ZMod p) = (z : ZMod p) := by
  have h1 := congrArg (Nat.cast : ℕ → ZMod p) (Nat.div_add_mod z m).symm
  push_cast at h1
  rw [(ZMod.natCast_eq_zero_iff m p).mpr hpm, zero_mul, zero_add] at h1
  exact h1.symm

private lemma powDAux_spec {p m : ℕ} (hpm : p ∣ m)
    (fuel D bx by_ e : ℕ) (he : e < 2 ^ fuel) :
    (⟨((powDAux fuel D bx by_ e m).1 : ZMod p),
      ((powDAux fuel D bx by_ e m).2 : ZMod p)⟩ : Quad p D) =
      (⟨(bx : ZMod p), (by_ : ZMod p)⟩ : Quad p D) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst this
    apply Quad.ext <;> simp [powDAux]
  | succ fuel ih =>
    unfold powDAux
    dsimp only
    split_ifs with he0 heven
    · subst he0
      apply Quad.ext <;> simp
    · have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      have ihh := ih (e / 2) hhalf
      set h := powDAux fuel D bx by_ (e / 2) m
      have heq : e = e / 2 + e / 2 := by omega
      have hcast1 : (((h.1 * h.1 + D * (h.2 * h.2)) % m : ℕ) : ZMod p) =
          (h.1 : ZMod p) * (h.1 : ZMod p) + (D : ZMod p) * (h.2 : ZMod p) * (h.2 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpm]; push_cast; ring
      have hcast2 : (((2 * h.1 * h.2) % m : ℕ) : ZMod p) =
          (h.1 : ZMod p) * (h.2 : ZMod p) + (h.2 : ZMod p) * (h.1 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpm]; push_cast; ring
      calc (⟨(((h.1 * h.1 + D * (h.2 * h.2)) % m : ℕ) : ZMod p),
              (((2 * h.1 * h.2) % m : ℕ) : ZMod p)⟩ : Quad p D)
          = ⟨(h.1 : ZMod p), (h.2 : ZMod p)⟩ * ⟨(h.1 : ZMod p), (h.2 : ZMod p)⟩ := by
              apply Quad.ext <;> simp [hcast1, hcast2]
        _ = (⟨(bx : ZMod p), (by_ : ZMod p)⟩ : Quad p D) ^ (e / 2) *
              (⟨(bx : ZMod p), (by_ : ZMod p)⟩ : Quad p D) ^ (e / 2) := by rw [ihh]
        _ = (⟨(bx : ZMod p), (by_ : ZMod p)⟩ : Quad p D) ^ e := by rw [← pow_add, ← heq]
    · have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      have ihh := ih (e / 2) hhalf
      set h := powDAux fuel D bx by_ (e / 2) m
      set sx := (h.1 * h.1 + D * (h.2 * h.2)) % m
      set sy := (2 * h.1 * h.2) % m
      have heq : e = e / 2 + e / 2 + 1 := by omega
      have hsq1 : (sx : ZMod p) = (h.1 : ZMod p) * (h.1 : ZMod p) + (D : ZMod p) * (h.2 : ZMod p) * (h.2 : ZMod p) := by
        simp only [sx]; rw [zmod_cast_mod_of_dvd hpm]; push_cast; ring
      have hsq2 : (sy : ZMod p) = (h.1 : ZMod p) * (h.2 : ZMod p) + (h.2 : ZMod p) * (h.1 : ZMod p) := by
        simp only [sy]; rw [zmod_cast_mod_of_dvd hpm]; push_cast; ring
      have hs_eq : (⟨(sx : ZMod p), (sy : ZMod p)⟩ : Quad p D) =
          (⟨(bx : ZMod p), (by_ : ZMod p)⟩ : Quad p D) ^ (e / 2 + e / 2) := by
        rw [pow_add, ← ihh]
        apply Quad.ext <;> simp [hsq1, hsq2]
      have hc1 : (((sx * bx + D * (sy * by_)) % m : ℕ) : ZMod p) =
          (sx : ZMod p) * (bx : ZMod p) + (D : ZMod p) * (sy : ZMod p) * (by_ : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpm]; push_cast; ring
      have hc2 : (((sx * by_ + sy * bx) % m : ℕ) : ZMod p) =
          (sx : ZMod p) * (by_ : ZMod p) + (sy : ZMod p) * (bx : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpm]; push_cast; ring
      calc (⟨(((sx * bx + D * (sy * by_)) % m : ℕ) : ZMod p),
              (((sx * by_ + sy * bx) % m : ℕ) : ZMod p)⟩ : Quad p D)
          = ⟨(sx : ZMod p), (sy : ZMod p)⟩ * ⟨(bx : ZMod p), (by_ : ZMod p)⟩ := by
              apply Quad.ext <;> simp [hc1, hc2]
        _ = (⟨(bx : ZMod p), (by_ : ZMod p)⟩ : Quad p D) ^ (e / 2 + e / 2) *
              ⟨(bx : ZMod p), (by_ : ZMod p)⟩ := by rw [hs_eq]
        _ = (⟨(bx : ZMod p), (by_ : ZMod p)⟩ : Quad p D) ^ e := by rw [← pow_succ, ← heq]

private lemma zmod_ne_zero_of_inv_mod {p m z u : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (hzu : (z * u) % m = 1) : (z : ZMod p) ≠ 0 := by
  intro hz
  rw [ZMod.natCast_eq_zero_iff] at hz
  have h1 : (z * u) % p = 1 % p := by
    rw [← Nat.mod_mod_of_dvd (z * u) hpm, hzu]
  have h2 : (z * u) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hz u)
  rw [h2, Nat.mod_eq_of_lt hp.one_lt] at h1
  omega

private lemma zmod_ne_one_of_sub_inv_mod {p m z u : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hpm : p ∣ m)
    (hzu : ((z + m - 1) * u) % m = 1) : (z : ZMod p) ≠ 1 := by
  intro hz
  have hne : ((z + m - 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_inv_mod hp hpm hzu
  have hplus : z + m - 1 + 1 = z + m := by omega
  have heq : ((z + m - 1 : ℕ) : ZMod p) + 1 = (z : ZMod p) := by
    have h1 := congrArg (Nat.cast : ℕ → ZMod p) hplus
    push_cast at h1
    rw [(ZMod.natCast_eq_zero_iff m p).mpr hpm, add_zero] at h1
    exact h1
  rw [hz] at heq
  apply hne
  calc ((z + m - 1 : ℕ) : ZMod p) = ((z + m - 1 : ℕ) : ZMod p) + 1 - 1 := by ring
    _ = 1 - 1 := by rw [heq]
    _ = 0 := sub_self 1

private lemma pow_prime_dvd_orderOf {M : Type*} [Monoid M] {u : M} {N q e : ℕ}
    (hq : q.Prime) (hqN : q ^ e ∣ N) (huN : u ^ N = 1) (hne : u ^ (N / q) ≠ 1) :
    q ^ e ∣ orderOf u := by
  have hdvd : orderOf u ∣ N := orderOf_dvd_iff_pow_eq_one.mpr huN
  set d := orderOf u
  by_contra hnot
  set g := Nat.gcd d (q ^ e)
  have hg_qe : g ∣ q ^ e := Nat.gcd_dvd_right d (q ^ e)
  obtain ⟨i, hi_le, hgi⟩ := (Nat.dvd_prime_pow hq).mp hg_qe
  have hi_lt : i < e := by
    by_contra hi_ge
    have he_eq : i = e := by omega
    rw [he_eq] at hgi
    exact hnot (hgi ▸ Nat.gcd_dvd_left d (q ^ e))
  have he_pos : 0 < e := by omega
  have hg_dvd_qe1 : g ∣ q ^ (e - 1) := by
    rw [hgi]
    exact Nat.pow_dvd_pow q (by omega)
  set d' := d / g
  have hd_eq : d = g * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d (q ^ e))).symm
  have hcop : Nat.Coprime d' q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro hqd
    have hq_dvd_d : q ^ (i + 1) ∣ d := by
      have : g * q ∣ g * d' := mul_dvd_mul_left g hqd
      rw [hgi, ← pow_succ] at this
      exact hd_eq ▸ hgi ▸ this
    have hq_dvd_qe : q ^ (i + 1) ∣ q ^ e := Nat.pow_dvd_pow q (by omega)
    have hq_dvd_g : q ^ (i + 1) ∣ g := Nat.dvd_gcd hq_dvd_d hq_dvd_qe
    rw [hgi] at hq_dvd_g
    have hle := Nat.le_of_dvd (pow_pos hq.pos i) hq_dvd_g
    have hlt := Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self i)
    rw [Nat.succ_eq_add_one] at hlt
    omega
  obtain ⟨k, hk⟩ := hqN
  have hgd' : g * d' ∣ q ^ e * k := hd_eq ▸ hk ▸ hdvd
  have h_qe_split : q ^ e = g * q ^ (e - i) := by
    rw [hgi, ← pow_add, Nat.add_sub_cancel' hi_le]
  rw [h_qe_split, mul_assoc] at hgd'
  have hg_pos : 0 < g := hgi ▸ pow_pos hq.pos i
  have hd'_dvd : d' ∣ q ^ (e - i) * k := Nat.dvd_of_mul_dvd_mul_left hg_pos hgd'
  have hcop_pow : Nat.Coprime d' (q ^ (e - i)) := hcop.pow_right (e - i)
  have hd'_k : d' ∣ k := hcop_pow.dvd_of_dvd_mul_left hd'_dvd
  have hd_div_q : d ∣ N / q := by
    have hN_q : N / q = q ^ (e - 1) * k := by
      have hqe_eq : q ^ e = q * q ^ (e - 1) := by rw [← pow_succ', Nat.sub_add_cancel he_pos]
      rw [hk, hqe_eq, mul_assoc, Nat.mul_div_right _ hq.pos]
    rw [hN_q, hd_eq]
    exact mul_dvd_mul hg_dvd_qe1 hd'_k
  exact hne (orderOf_dvd_iff_pow_eq_one.mp hd_div_q)

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictInc (b :: t)

private lemma strictInc_pairwise_lt : ∀ l : List ℕ, isStrictInc l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictInc_pairwise_lt (b :: t) h.2
    rw [List.pairwise_cons] at ih ⊢
    exact ⟨fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact h.1
      · exact h.1.trans (ih.1 x hxt), List.pairwise_cons.mpr ih⟩

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ xs : List ℕ, (∀ x ∈ xs, Nat.Coprime a x) → Nat.Coprime a xs.prod
  | [], _ => Nat.coprime_one_right a
  | x :: xs, h => by
    rw [List.prod_cons]
    exact (h x (by simp)).mul_right (coprime_list_prod_right xs (fun y hy => h y (by simp [hy])))

private lemma prod_dvd_of_pairwise_coprime {xs : List ℕ}
    (hcop : xs.Pairwise Nat.Coprime) {m : ℕ} (hdvd : ∀ x ∈ xs, x ∣ m) : xs.prod ∣ m := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hcop
    rw [List.prod_cons]
    have ha : a ∣ m := hdvd a (by simp)
    have ht : t.prod ∣ m := ih hcop.2 (fun x hx => hdvd x (by simp [hx]))
    exact (coprime_list_prod_right t hcop.1).mul_dvd_of_dvd_of_dvd ha ht

private inductive PrimCert : Type
  | small (N : ℕ)
  | pock (N a : ℕ) (qs : List (PrimCert × ℕ × ℕ))
  | morr (N D uD x y : ℕ) (qs : List (PrimCert × ℕ × ℕ × ℕ))

private def PrimCert.val : PrimCert → ℕ
  | .small N => N
  | .pock N _ _ => N
  | .morr N _ _ _ _ _ => N

private def bound480 : ℕ := 2 ^ 240 * 2 ^ 240

private lemma bound480_eq : bound480 = 2 ^ 480 := by
  unfold bound480; rw [← pow_add]

mutual
private def checkCert (fuel : ℕ) : PrimCert → Bool
  | .small N => smallPrimeBool N
  | .pock N a qs =>
    let F := (qs.map (fun pe => pe.1.val ^ pe.2.1)).prod
    decide (1 < N) && decide (N + 1 < bound480) && decide (a < N) &&
    decide (powModAux fuel a (N - 1) N = 1) &&
    decide (1 < F) && decide ((N - 1) % F = 0) && decide (N < F * F) &&
    isStrictInc (qs.map (fun pe => pe.1.val)) &&
    checkPockList fuel a N qs
  | .morr N D uD x y qs =>
    let F := (qs.map (fun pe => pe.1.val ^ pe.2.1)).prod
    decide (1 < N) && decide (N + 1 < bound480) && decide (N % 2 = 1) &&
    decide (0 < D) && decide ((D * uD) % N = 1) &&
    decide (x < N) && decide (y < N) && decide ((x * x) % N = (D * (y * y) + 1) % N) &&
    decide (powDAux fuel D x y (N + 1) N = (1, 0)) &&
    decide (1 < F) && decide ((N + 1) % F = 0) && decide (N < (F - 1) * (F - 1)) &&
    isStrictInc (qs.map (fun pe => pe.1.val)) &&
    checkMorrList fuel D x y N qs

private def checkPockList (fuel a N : ℕ) : List (PrimCert × ℕ × ℕ) → Bool
  | [] => true
  | pe :: rest =>
    let r := powModAux fuel a ((N - 1) / pe.1.val) N
    decide (0 < pe.2.1) && decide (1 < pe.1.val) &&
    decide (((r + N - 1) * pe.2.2) % N = 1) &&
    checkCert fuel pe.1 && checkPockList fuel a N rest

private def checkMorrList (fuel D x y N : ℕ) : List (PrimCert × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | pe :: rest =>
    let pq := powDAux fuel D x y ((N + 1) / pe.1.val) N
    decide (0 < pe.2.1) && decide (1 < pe.1.val) &&
    (if pe.2.2.1 = 0 then decide (((pq.1 + N - 1) * pe.2.2.2) % N = 1)
     else decide ((pq.2 * pe.2.2.2) % N = 1)) &&
    checkCert fuel pe.1 && checkMorrList fuel D x y N rest
end

private lemma quad_morr_pow_bound {p D bx by_ : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hD0 : (D : ZMod p) ≠ 0)
    (hnorm : (bx : ZMod p) ^ 2 = (D : ZMod p) * (by_ : ZMod p) ^ 2 + 1) :
    ∃ M : ℕ, 0 < M ∧ M ≤ p + 1 ∧
      (⟨(bx : ZMod p), (by_ : ZMod p)⟩ : Quad p D) ^ M = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set β : Quad p D := ⟨(bx : ZMod p), (by_ : ZMod p)⟩
  set βconj : Quad p D := ⟨(bx : ZMod p), -(by_ : ZMod p)⟩
  have hconj : β * βconj = 1 := by
    apply Quad.ext
    · simp only [β, βconj, quad_mul_x, quad_one_x]
      linear_combination hnorm
    · simp only [β, βconj, quad_mul_y, quad_one_y]
      ring
  have hp_odd : p = 2 * (p / 2) + 1 := by
    have := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hchar : (p : Quad p D) = 0 := by
    apply Quad.ext <;> simp
  have hsplit : β = ⟨(bx : ZMod p), 0⟩ + ⟨(by_ : ZMod p), 0⟩ * ⟨0, 1⟩ := by
    apply Quad.ext <;> simp [β]
  have hpow_add := add_pow_prime_eq' (R := Quad p D) hp ⟨(bx : ZMod p), 0⟩ (⟨(by_ : ZMod p), 0⟩ * ⟨0, 1⟩)
  rw [← hsplit, hchar, zero_mul, add_zero] at hpow_add
  have hfst : (⟨(bx : ZMod p), 0⟩ : Quad p D) ^ p = ⟨(bx : ZMod p), 0⟩ := by
    rw [quad_fst_pow, ZMod.pow_card]
  have hy : (⟨(by_ : ZMod p), 0⟩ : Quad p D) ^ p = ⟨(by_ : ZMod p), 0⟩ := by
    rw [quad_fst_pow, ZMod.pow_card]
  have hω2 : (⟨0, 1⟩ : Quad p D) ^ 2 = ⟨(D : ZMod p), 0⟩ := by
    rw [sq]; apply Quad.ext <;> simp
  have hωp : (⟨0, 1⟩ : Quad p D) ^ p = ⟨(D : ZMod p) ^ (p / 2), 0⟩ * ⟨0, 1⟩ := by
    have h1 : (⟨0, 1⟩ : Quad p D) ^ p = (⟨0, 1⟩ : Quad p D) ^ (2 * (p / 2) + 1) :=
      congrArg (fun k => (⟨0, 1⟩ : Quad p D) ^ k) hp_odd
    rw [h1, pow_succ, pow_mul, hω2, quad_fst_pow]
  have hs_sq : ((D : ZMod p) ^ (p / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, show 2 * (p / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hD0
  have hβp : β ^ p = ⟨(bx : ZMod p), (D : ZMod p) ^ (p / 2) * (by_ : ZMod p)⟩ := by
    rw [hpow_add, hfst, mul_pow, hy, hωp]
    apply Quad.ext
    · simp
    · simp
      ring
  rcases sq_eq_one_iff.mp hs_sq with hs1 | hsm1
  · have hβp_eq : β ^ p = β := by rw [hβp, hs1, one_mul]
    refine ⟨p - 1, by have := hp.two_le; omega, by omega, ?_⟩
    calc β ^ (p - 1) = β ^ (p - 1) * (β * βconj) := by rw [hconj, mul_one]
      _ = (β ^ (p - 1) * β) * βconj := by ring
      _ = β ^ p * βconj := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      _ = β * βconj := by rw [hβp_eq]
      _ = 1 := hconj
  · have hβp_eq : β ^ p = βconj := by rw [hβp, hsm1, neg_one_mul]
    refine ⟨p + 1, by omega, le_rfl, ?_⟩
    rw [pow_succ, hβp_eq, mul_comm]
    exact hconj

mutual
private lemma checkPockList_spec (a N : ℕ) :
    ∀ qs : List (PrimCert × ℕ × ℕ), checkPockList 480 a N qs = true →
    ∀ pe ∈ qs, 0 < pe.2.1 ∧ 1 < pe.1.val ∧
      ((powModAux 480 a ((N - 1) / pe.1.val) N + N - 1) * pe.2.2) % N = 1 ∧
      pe.1.val.Prime
  | [], _, _, hpe => by simp at hpe
  | pe0 :: rest, h, pe, hpe => by
    unfold checkPockList at h
    dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨he_pos, hq1⟩, hinv⟩, hcert⟩, hrest⟩ := h
    rcases List.mem_cons.mp hpe with h_eq | hmem
    · rw [h_eq]
      exact ⟨he_pos, hq1, hinv, cert_prime pe0.1 hcert⟩
    · exact checkPockList_spec a N rest hrest pe hmem

private lemma checkMorrList_spec (D x y N : ℕ) :
    ∀ qs : List (PrimCert × ℕ × ℕ × ℕ), checkMorrList 480 D x y N qs = true →
    ∀ pe ∈ qs, 0 < pe.2.1 ∧ 1 < pe.1.val ∧
      (if pe.2.2.1 = 0 then (((powDAux 480 D x y ((N + 1) / pe.1.val) N).1 + N - 1) * pe.2.2.2) % N = 1
       else ((powDAux 480 D x y ((N + 1) / pe.1.val) N).2 * pe.2.2.2) % N = 1) ∧
      pe.1.val.Prime
  | [], _, _, hpe => by simp at hpe
  | pe0 :: rest, h, pe, hpe => by
    unfold checkMorrList at h
    dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨he_pos, hq1⟩, hinv⟩, hcert⟩, hrest⟩ := h
    rcases List.mem_cons.mp hpe with h_eq | hmem
    · rw [h_eq]
      refine ⟨he_pos, hq1, ?_, cert_prime pe0.1 hcert⟩
      split_ifs at hinv ⊢ with hk <;> simpa [decide_eq_true_eq] using hinv
    · exact checkMorrList_spec D x y N rest hrest pe hmem

private lemma cert_prime : ∀ c : PrimCert, checkCert 480 c = true → c.val.Prime
  | .small N, h => by
    unfold checkCert at h
    exact prime_of_smallPrimeBool h
  | .pock N a qs, h => by
    unfold checkCert at h
    dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hN1, hNfuel_b⟩, haN⟩, ha_pow⟩, hF1⟩, hF_dvd⟩, hN_FF⟩, hinc⟩, hlist⟩ := h
    have hNfuel : N + 1 < 2 ^ 480 := bound480_eq ▸ hNfuel_b
    set F := (qs.map (fun pe => pe.1.val ^ pe.2.1)).prod
    have hall := checkPockList_spec a N qs hlist
    change N.Prime
    by_contra hnot
    set p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpN : p ∣ N := Nat.minFac_dvd N
    have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
    have : Fact p.Prime := ⟨hp⟩
    have ha_mod : a ^ (N - 1) % N = 1 := by
      rwa [← powModAux_eq 480 a (N - 1) N hN1 (by omega)]
    have ha_ne0 : (a : ZMod p) ≠ 0 := by
      intro hz
      have hz_pow : ((a ^ (N - 1) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_pow, hz, zero_pow (by omega)]
      have h1_mod : ((a ^ (N - 1) % N : ℕ) : ZMod p) = ((a ^ (N - 1) : ℕ) : ZMod p) :=
        zmod_cast_mod_of_dvd hpN _
      rw [ha_mod, Nat.cast_one] at h1_mod
      rw [← h1_mod] at hz_pow
      exact one_ne_zero hz_pow
    let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne0
    have hu_N1 : u ^ (N - 1) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      have h1 := congrArg (Nat.cast : ℕ → ZMod p) ha_mod
      rw [zmod_cast_mod_of_dvd hpN, Nat.cast_one, Nat.cast_pow] at h1
      exact h1
    have hu_p1 : u ^ (p - 1) = 1 := ZMod.units_pow_card_sub_one_eq_one p u
    have hq_dvd_ord : ∀ pe ∈ qs, pe.1.val ^ pe.2.1 ∣ orderOf u := by
      intro pe hpe
      obtain ⟨he_pos, hq1, hinv, hq_prime⟩ := hall pe hpe
      have hq_dvd_F : pe.1.val ^ pe.2.1 ∣ F := List.dvd_prod (List.mem_map.mpr ⟨pe, hpe, rfl⟩)
      have hq_dvd_N1 : pe.1.val ^ pe.2.1 ∣ N - 1 := hq_dvd_F.trans (Nat.dvd_of_mod_eq_zero hF_dvd)
      have hr_eq : powModAux 480 a ((N - 1) / pe.1.val) N = a ^ ((N - 1) / pe.1.val) % N :=
        powModAux_eq 480 a ((N - 1) / pe.1.val) N hN1 (by
          have : (N - 1) / pe.1.val ≤ N - 1 := Nat.div_le_self _ _
          omega)
      rw [hr_eq] at hinv
      have hne1 : ((a ^ ((N - 1) / pe.1.val) % N : ℕ) : ZMod p) ≠ 1 :=
        zmod_ne_one_of_sub_inv_mod hp (by omega) hpN hinv
      have hu_ne1 : u ^ ((N - 1) / pe.1.val) ≠ 1 := by
        intro heq
        apply hne1
        have hv := congrArg Units.val heq
        simp only [Units.val_pow_eq_pow_val, Units.val_one] at hv
        rw [zmod_cast_mod_of_dvd hpN, Nat.cast_pow]
        exact hv
      exact pow_prime_dvd_orderOf hq_prime hq_dvd_N1 hu_N1 hu_ne1
    have hcop_pair : (qs.map (fun pe => pe.1.val ^ pe.2.1)).Pairwise Nat.Coprime := by
      have hlt := strictInc_pairwise_lt _ hinc
      rw [List.pairwise_map] at hlt ⊢
      refine hlt.imp_of_mem ?_
      intro x y hx hy hxy
      have hpx := (hall x hx).2.2.2
      have hpy := (hall y hy).2.2.2
      exact ((Nat.coprime_primes hpx hpy).mpr (by omega)).pow x.2.1 y.2.1
    have hF_dvd_ord : F ∣ orderOf u :=
      prod_dvd_of_pairwise_coprime hcop_pair (by
        intro z hz
        obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hz
        exact hq_dvd_ord pe hpe)
    have hord_dvd_p1 : orderOf u ∣ p - 1 := orderOf_dvd_iff_pow_eq_one.mpr hu_p1
    have hF_dvd_p1 : F ∣ p - 1 := hF_dvd_ord.trans hord_dvd_p1
    have hF_le : F ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hF_dvd_p1
    have hFF : F * F < p * p := Nat.mul_lt_mul_of_lt_of_le' (by omega) (by omega) (by omega)
    rw [sq] at hp_sq
    omega
  | .morr N D uD x y qs, h => by
    unfold checkCert at h
    dsimp only at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hN1, hNfuel_b⟩, hNodd⟩, hD0⟩, huD⟩, hxN⟩, hyN⟩, hnorm⟩, hpowN1⟩, hF1⟩, hF_dvd⟩, hN_FF⟩, hinc⟩, hlist⟩ := h
    have hNfuel : N + 1 < 2 ^ 480 := bound480_eq ▸ hNfuel_b
    set F := (qs.map (fun pe => pe.1.val ^ pe.2.1)).prod
    have hall := checkMorrList_spec D x y N qs hlist
    change N.Prime
    by_contra hnot
    set p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpN : p ∣ N := Nat.minFac_dvd N
    have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
    have hp2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpN
      omega
    have hD_ne0 : (D : ZMod p) ≠ 0 := zmod_ne_zero_of_inv_mod hp hpN huD
    have hnorm_p : (x : ZMod p) ^ 2 = (D : ZMod p) * (y : ZMod p) ^ 2 + 1 := by
      have h1 := congrArg (Nat.cast : ℕ → ZMod p) hnorm
      rw [zmod_cast_mod_of_dvd hpN, zmod_cast_mod_of_dvd hpN] at h1
      push_cast at h1
      linear_combination h1
    obtain ⟨M, hM0, hMp1, hβM⟩ := quad_morr_pow_bound hp hp2 hD_ne0 hnorm_p
    set β : Quad p D := ⟨(x : ZMod p), (y : ZMod p)⟩
    set βconj : Quad p D := ⟨(x : ZMod p), -(y : ZMod p)⟩
    have hconj : β * βconj = 1 := by
      apply Quad.ext
      · simp only [β, βconj, quad_mul_x, quad_one_x]
        linear_combination hnorm_p
      · simp only [β, βconj, quad_mul_y, quad_one_y]
        ring
    let u : (Quad p D)ˣ := ⟨β, βconj, hconj, mul_comm βconj β ▸ hconj⟩
    have hu_M : u ^ M = 1 := by
      apply Units.ext
      change β ^ M = 1
      exact hβM
    have hβN1 : β ^ (N + 1) = 1 := by
      have hs := powDAux_spec hpN 480 D x y (N + 1) hNfuel
      rw [hpowN1] at hs
      apply Quad.ext
      · change (β ^ (N + 1)).x = 1
        simpa using (congrArg Quad.x hs).symm
      · change (β ^ (N + 1)).y = 0
        simpa using (congrArg Quad.y hs).symm
    have hu_N1 : u ^ (N + 1) = 1 := by
      apply Units.ext
      change β ^ (N + 1) = 1
      exact hβN1
    have hq_dvd_ord : ∀ pe ∈ qs, pe.1.val ^ pe.2.1 ∣ orderOf u := by
      intro pe hpe
      obtain ⟨he_pos, hq1, hinv, hq_prime⟩ := hall pe hpe
      have hq_dvd_F : pe.1.val ^ pe.2.1 ∣ F := List.dvd_prod (List.mem_map.mpr ⟨pe, hpe, rfl⟩)
      have hq_dvd_N1 : pe.1.val ^ pe.2.1 ∣ N + 1 := hq_dvd_F.trans (Nat.dvd_of_mod_eq_zero hF_dvd)
      have hs := powDAux_spec hpN 480 D x y ((N + 1) / pe.1.val) (by
        have : (N + 1) / pe.1.val ≤ N + 1 := Nat.div_le_self _ _
        omega)
      set pq := powDAux 480 D x y ((N + 1) / pe.1.val) N
      have hβ_ne1 : β ^ ((N + 1) / pe.1.val) ≠ 1 := by
        intro heq1
        rw [heq1] at hs
        split_ifs at hinv with hkind
        · have hx1 : (pq.1 : ZMod p) = 1 := congrArg Quad.x hs
          exact zmod_ne_one_of_sub_inv_mod hp (by omega) hpN hinv hx1
        · have hy0 : (pq.2 : ZMod p) = 0 := congrArg Quad.y hs
          exact zmod_ne_zero_of_inv_mod hp hpN hinv hy0
      have hu_ne1 : u ^ ((N + 1) / pe.1.val) ≠ 1 := by
        intro heq
        apply hβ_ne1
        have := congrArg Units.val heq
        simpa [u] using this
      exact pow_prime_dvd_orderOf hq_prime hq_dvd_N1 hu_N1 hu_ne1
    have hcop_pair : (qs.map (fun pe => pe.1.val ^ pe.2.1)).Pairwise Nat.Coprime := by
      have hlt := strictInc_pairwise_lt _ hinc
      rw [List.pairwise_map] at hlt ⊢
      refine hlt.imp_of_mem ?_
      intro a b ha hb hxy
      have hpa := (hall a ha).2.2.2
      have hpb := (hall b hb).2.2.2
      exact ((Nat.coprime_primes hpa hpb).mpr (by omega)).pow a.2.1 b.2.1
    have hF_dvd_ord : F ∣ orderOf u :=
      prod_dvd_of_pairwise_coprime hcop_pair (by
        intro z hz
        obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hz
        exact hq_dvd_ord pe hpe)
    have hord_dvd_M : orderOf u ∣ M := orderOf_dvd_iff_pow_eq_one.mpr hu_M
    have hF_le : F ≤ p + 1 := (Nat.le_of_dvd hM0 (hF_dvd_ord.trans hord_dvd_M)).trans hMp1
    have hFF : (F - 1) * (F - 1) ≤ p * p := by
      have : F - 1 ≤ p := by omega
      exact Nat.mul_le_mul this this
    rw [sq] at hp_sq
    omega
end

private def checkDivs (start X : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs =>
    decide (1 < q) && decide (q < X + start) && decide ((X + start) % q = 0) &&
      checkDivs (start + 1) X qs

private lemma checkDivs_spec (X : ℕ) :
    ∀ qs : List ℕ, ∀ start d : ℕ,
    checkDivs start X qs = true → start ≤ d → d < start + qs.length →
    ¬ (X + d).Prime
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | q :: qs, start, d, h, h1, h2 => by
    unfold checkDivs at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hq1, hqlt⟩, hqmod⟩, hrest⟩ := h
    by_cases heq : d = start
    · subst heq
      intro hpd
      rcases hpd.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hqmod) with h_1 | hself <;> omega
    · exact checkDivs_spec X qs (start + 1) d hrest (by omega) (by simp at h2; omega)

private lemma nthPrime_eq (n pn : ℕ) (hp : pn.Prime)
    (hc : ((Finset.range pn).filter Nat.Prime).card = n - 1) :
    prime n = pn := by
  unfold prime
  rw [← Nat.nth_count hp, Nat.count_eq_card_filter_range, hc]

private lemma primorial_step {a b : ℕ} (hb : b.Prime) (hab : a < b)
    (hnone : ∀ m ∈ Finset.Ioo a b, ¬ m.Prime) :
    primorial b = primorial a * b := by
  unfold primorial
  have hsub : (Finset.range (b + 1)).filter Nat.Prime =
      insert b ((Finset.range (a + 1)).filter Nat.Prime) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hm, hmp⟩
      by_cases hmb : m = b
      · exact Or.inl hmb
      · by_cases hma : m ≤ a
        · exact Or.inr ⟨by omega, hmp⟩
        · exact absurd hmp (hnone m (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩))
    · rintro (rfl | ⟨hm, hmp⟩)
      · exact ⟨by omega, hb⟩
      · exact ⟨by omega, hmp⟩
  rw [hsub, Finset.prod_insert]
  · ring
  · simp only [Finset.mem_filter, Finset.mem_range]
    intro h; omega

private lemma primorial_p1 : primorial 2 = 2 := by decide
private lemma primorial_p2 : primorial 3 = 6 := by
  rw [primorial_step (a := 2) (by decide) (by decide) (by decide), primorial_p1]
private lemma primorial_p3 : primorial 5 = 30 := by
  rw [primorial_step (a := 3) (by decide) (by decide) (by decide), primorial_p2]
private lemma primorial_p4 : primorial 7 = 210 := by
  rw [primorial_step (a := 5) (by decide) (by decide) (by decide), primorial_p3]
private lemma primorial_p5 : primorial 11 = 2310 := by
  rw [primorial_step (a := 7) (by decide) (by decide) (by decide), primorial_p4]
private lemma primorial_p6 : primorial 13 = 30030 := by
  rw [primorial_step (a := 11) (by decide) (by decide) (by decide), primorial_p5]
private lemma primorial_p7 : primorial 17 = 510510 := by
  rw [primorial_step (a := 13) (by decide) (by decide) (by decide), primorial_p6]
private lemma primorial_p8 : primorial 19 = 9699690 := by
  rw [primorial_step (a := 17) (by decide) (by decide) (by decide), primorial_p7]
private lemma primorial_p9 : primorial 23 = 223092870 := by
  rw [primorial_step (a := 19) (by decide) (by decide) (by decide), primorial_p8]
private lemma primorial_p10 : primorial 29 = 6469693230 := by
  rw [primorial_step (a := 23) (by decide) (by decide) (by decide), primorial_p9]
private lemma primorial_p11 : primorial 31 = 200560490130 := by
  rw [primorial_step (a := 29) (by decide) (by decide) (by decide), primorial_p10]
private lemma primorial_p12 : primorial 37 = 7420738134810 := by
  rw [primorial_step (a := 31) (by decide) (by decide) (by decide), primorial_p11]
private lemma primorial_p13 : primorial 41 = 304250263527210 := by
  rw [primorial_step (a := 37) (by decide) (by decide) (by decide), primorial_p12]
private lemma primorial_p14 : primorial 43 = 13082761331670030 := by
  rw [primorial_step (a := 41) (by decide) (by decide) (by decide), primorial_p13]
private lemma primorial_p15 : primorial 47 = 614889782588491410 := by
  rw [primorial_step (a := 43) (by decide) (by decide) (by decide), primorial_p14]
private lemma primorial_p16 : primorial 53 = 32589158477190044730 := by
  rw [primorial_step (a := 47) (by decide) (by decide) (by decide), primorial_p15]
private lemma primorial_p17 : primorial 59 = 1922760350154212639070 := by
  rw [primorial_step (a := 53) (by decide) (by decide) (by decide), primorial_p16]
private lemma primorial_p18 : primorial 61 = 117288381359406970983270 := by
  rw [primorial_step (a := 59) (by decide) (by decide) (by decide), primorial_p17]
private lemma primorial_p19 : primorial 67 = 7858321551080267055879090 := by
  rw [primorial_step (a := 61) (by decide) (by decide) (by decide), primorial_p18]
private lemma primorial_p20 : primorial 71 = 557940830126698960967415390 := by
  rw [primorial_step (a := 67) (by decide) (by decide) (by decide), primorial_p19]
private lemma primorial_p21 : primorial 73 = 40729680599249024150621323470 := by
  rw [primorial_step (a := 71) (by decide) (by decide) (by decide), primorial_p20]
private lemma primorial_p22 : primorial 79 = 3217644767340672907899084554130 := by
  rw [primorial_step (a := 73) (by decide) (by decide) (by decide), primorial_p21]
private lemma primorial_p23 : primorial 83 = 267064515689275851355624017992790 := by
  rw [primorial_step (a := 79) (by decide) (by decide) (by decide), primorial_p22]
private lemma primorial_p24 : primorial 89 = 23768741896345550770650537601358310 := by
  rw [primorial_step (a := 83) (by decide) (by decide) (by decide), primorial_p23]
private lemma primorial_p25 : primorial 97 = 2305567963945518424753102147331756070 := by
  rw [primorial_step (a := 89) (by decide) (by decide) (by decide), primorial_p24]
private lemma primorial_p26 : primorial 101 = 232862364358497360900063316880507363070 := by
  rw [primorial_step (a := 97) (by decide) (by decide) (by decide), primorial_p25]
private lemma primorial_p27 : primorial 103 = 23984823528925228172706521638692258396210 := by
  rw [primorial_step (a := 101) (by decide) (by decide) (by decide), primorial_p26]
private lemma primorial_p28 : primorial 107 = 2566376117594999414479597815340071648394470 := by
  rw [primorial_step (a := 103) (by decide) (by decide) (by decide), primorial_p27]
private lemma primorial_p29 : primorial 109 = 279734996817854936178276161872067809674997230 := by
  rw [primorial_step (a := 107) (by decide) (by decide) (by decide), primorial_p28]
private lemma primorial_p30 : primorial 113 = 31610054640417607788145206291543662493274686990 := by
  rw [primorial_step (a := 109) (by decide) (by decide) (by decide), primorial_p29]

private def cert_7_data : PrimCert :=
  PrimCert.pock 696729629 2 [
    (PrimCert.small 2, 2, 348364814),
    (PrimCert.small 7, 2, 251743040),
    (PrimCert.pock 1789 2 [
      (PrimCert.small 149, 1, 1571)
    ], 1, 417141268)
  ]

private lemma cert_7_ok : checkCert 480 cert_7_data = true := by decide +kernel

private lemma prime_7_val : prime 7 = 17 :=
  nthPrime_eq 7 17 (by decide) (by decide)

private lemma x_7_val : x 7 = 696729600 := by
  unfold x
  rw [prime_7_val, primorial_p7]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_7 : (¬ ∃ p : ℕ, p.Prime ∧ x 7 + 1 < p ∧ p < x 7 + (prime 7 / 2 + 1) ^ 2) →
    (a 7).Prime := by
  intro hno
  have hp : (696729629 : ℕ).Prime := cert_prime cert_7_data cert_7_ok
  rw [x_7_val, prime_7_val] at hno
  exact False.elim (hno ⟨696729629, hp, by omega, by omega⟩)

private def cert_8_data : PrimCert :=
  PrimCert.pock 12541132817 3 [
    (PrimCert.small 2, 4, 6270566408),
    (PrimCert.pock 6983 2 [
      (PrimCert.pock 3491 2 [
        (PrimCert.small 349, 1, 3218)
      ], 1, 2328)
    ], 1, 2764704112),
    (PrimCert.pock 112247 5 [
      (PrimCert.small 2, 1, 56123),
      (PrimCert.pock 56123 2 [
        (PrimCert.pock 2551 2 [
          (PrimCert.small 5, 2, 1784),
          (PrimCert.small 17, 1, 1135)
        ], 1, 44678)
      ], 1, 4677)
    ], 1, 8373102090)
  ]

private lemma cert_8_ok : checkCert 480 cert_8_data = true := by decide +kernel

private lemma prime_8_val : prime 8 = 19 :=
  nthPrime_eq 8 19 (by decide) (by decide)

private lemma x_8_val : x 8 = 12541132800 := by
  unfold x
  rw [prime_8_val, primorial_p8]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_8 : (¬ ∃ p : ℕ, p.Prime ∧ x 8 + 1 < p ∧ p < x 8 + (prime 8 / 2 + 1) ^ 2) →
    (a 8).Prime := by
  intro hno
  have hp : (12541132817 : ℕ).Prime := cert_prime cert_8_data cert_8_ok
  rw [x_8_val, prime_8_val] at hno
  exact False.elim (hno ⟨12541132817, hp, by omega, by omega⟩)

private def cert_9_data : PrimCert :=
  PrimCert.pock 115880067072017 3 [
    (PrimCert.small 2, 4, 57940033536008),
    (PrimCert.small 13, 1, 63029097054329),
    (PrimCert.small 17, 1, 35982233934440),
    (PrimCert.small 59, 1, 8055204780473),
    (PrimCert.small 127, 1, 85734776845810)
  ]

private lemma cert_9_ok : checkCert 480 cert_9_data = true := by decide +kernel

private lemma prime_9_val : prime 9 = 23 :=
  nthPrime_eq 9 23 (by decide) (by decide)

private lemma x_9_val : x 9 = 115880067072000 := by
  unfold x
  rw [prime_9_val, primorial_p9]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_9 : (¬ ∃ p : ℕ, p.Prime ∧ x 9 + 1 < p ∧ p < x 9 + (prime 9 / 2 + 1) ^ 2) →
    (a 9).Prime := by
  intro hno
  have hp : (115880067072017 : ℕ).Prime := cert_prime cert_9_data cert_9_ok
  rw [x_9_val, prime_9_val] at hno
  exact False.elim (hno ⟨115880067072017, hp, by omega, by omega⟩)

private def cert_10_data : PrimCert :=
  PrimCert.pock 1366643159020339200397 7 [
    (PrimCert.small 2, 2, 683321579510169600198),
    (PrimCert.small 3, 2, 815330471730660630323),
    (PrimCert.small 11, 1, 803993507116661423800),
    (PrimCert.small 41, 1, 604096327351238043432),
    (PrimCert.small 163, 1, 1264871039279040883124),
    (PrimCert.pock 90901 2 [
      (PrimCert.small 5, 2, 12470),
      (PrimCert.small 101, 1, 70782)
    ], 1, 310285483874684082719)
  ]

private lemma cert_10_ok : checkCert 480 cert_10_data = true := by decide +kernel

private lemma prime_10_val : prime 10 = 29 :=
  nthPrime_eq 10 29 (by decide) (by decide)

private lemma x_10_val : x 10 = 1366643159020339200000 := by
  unfold x
  rw [prime_10_val, primorial_p10]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private def divs10_a : List ℕ := [2, 3, 2, 5, 2, 7, 2, 3, 2, 11, 2, 13, 2, 3, 2, 97, 2, 10789, 2, 3, 2, 305033, 2, 5, 2, 3, 2, 1597, 2, 17, 2, 3, 2, 5, 2, 43, 2, 3, 2, 29, 2, 19, 2, 3, 2, 829, 2, 7, 2, 3, 2, 34961, 2, 5, 2, 3, 2, 293, 2, 1100909, 2, 3, 2, 5, 2, 751, 2, 3, 2, 38691559, 2, 81834359, 2, 3, 2, 7, 2, 73, 2, 3, 2, 59, 2, 5, 2, 3, 2, 151, 2, 7, 2, 3, 2, 5, 2, 823, 2, 3, 2, 47, 2, 1801, 2, 3, 2, 2221, 2, 41, 2, 3, 2, 34177127, 2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 19961, 2, 3, 2, 6216780989, 2, 7, 2, 3, 2, 31, 2, 661361, 2, 3, 2, 11, 2, 5, 2, 3, 2, 61, 2, 1319, 2, 3, 2, 5, 2, 19, 2, 3, 2, 7, 2, 6679953697, 2, 3, 2, 17, 2, 13, 2, 3, 2, 11611354123, 2, 5, 2, 3, 2, 58943, 2, 101, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2, 463, 2, 3, 2, 272535017, 2, 31, 2, 3]
private def divs10_b : List ℕ := [2, 7, 2, 5, 2, 3, 2, 11, 2, 97, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 87559, 2, 3, 2, 109, 2, 17328851, 2, 3, 2, 19, 2, 5, 2, 3, 2, 347, 2, 322009, 2, 3, 2, 5, 2, 13, 2, 3, 2, 53, 2, 11, 2, 3, 2, 5197, 2, 7, 2, 3, 2, 281, 2, 5, 2, 3, 2, 17, 2, 19, 2, 3, 2, 5, 2, 186859, 2, 3, 2, 419, 2, 4723, 2, 3, 2, 7, 2, 47, 2, 3, 2, 149, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 23, 2, 3, 2, 2027, 2, 131, 2, 3, 2, 84859, 2, 11, 2, 3, 2, 31, 2, 5, 2, 3, 2, 7, 2, 29, 2, 3, 2, 5, 2, 17, 2, 3, 2, 11, 2, 7, 2, 3, 2, 19, 2, 107, 2, 3, 2, 23, 2, 5, 2, 3, 2, 113, 2, 5791, 2, 3, 2, 5, 2, 89, 2, 3, 2, 7, 2, 39113, 2, 3, 2, 13, 2, 241, 2, 3, 2, 47, 2, 5, 2, 3, 2, 29, 2, 151, 2, 3, 2, 5, 2]

private lemma divs10_a_len : divs10_a.length = 200 := by decide +kernel
private lemma divs10_b_len : divs10_b.length = 195 := by decide +kernel

private lemma divs10_a_ok : checkDivs 2 1366643159020339200000 divs10_a = true := by decide +kernel
private lemma divs10_b_ok : checkDivs 202 1366643159020339200000 divs10_b = true := by decide +kernel

private lemma case_10 : (a 10).Prime := by
  have hp397 : (1366643159020339200397 : ℕ).Prime := cert_prime cert_10_data cert_10_ok
  have hcomp : ∀ d : ℕ, 2 ≤ d → d ≤ 396 → ¬ (1366643159020339200000 + d).Prime := by
    intro d hd2 hd396
    by_cases hsplit : d < 202
    · exact checkDivs_spec 1366643159020339200000 divs10_a 2 d divs10_a_ok hd2 (by rw [divs10_a_len]; omega)
    · exact checkDivs_spec 1366643159020339200000 divs10_b 202 d divs10_b_ok (by omega) (by rw [divs10_b_len]; omega)
  have hsInf : sInf {p : ℕ | p.Prime ∧ x 10 + 1 < p} = 1366643159020339200397 := by
    rw [x_10_val]
    apply le_antisymm
    · exact Nat.sInf_le ⟨hp397, by omega⟩
    · refine le_csInf ?_ ?_
      · exact ⟨1366643159020339200397, hp397, by omega⟩
      · rintro q ⟨hq_prime, hq_gt⟩
        by_contra hlt
        have hq_lt : q < 1366643159020339200000 + 397 := by omega
        have hq_ge : 1366643159020339200000 + 2 ≤ q := by omega
        have hd_eq : 1366643159020339200000 + (q - 1366643159020339200000) = q := by omega
        rw [← hd_eq] at hq_prime
        exact hcomp (q - 1366643159020339200000) (by omega) (by omega) hq_prime
  have ha10 : a 10 = 397 := by
    unfold a
    rw [hsInf, x_10_val]
  rw [ha10]
  decide +kernel

private def cert_11_data : PrimCert :=
  PrimCert.pock 40999294770610176000047 5 [
    (PrimCert.small 2, 1, 20499647385305088000023),
    (PrimCert.small 17, 1, 27083184349663370177968),
    (PrimCert.pock 6131 2 [
      (PrimCert.pock 613 2 [
        (PrimCert.small 3, 2, 182),
        (PrimCert.small 17, 1, 197)
      ], 1, 5256)
    ], 1, 16201129749198333413891),
    (PrimCert.pock 7333 2 [
      (PrimCert.small 13, 1, 3241),
      (PrimCert.small 47, 1, 5179)
    ], 1, 1545295498738819185288),
    (PrimCert.pock 26821586837753 3 [
      (PrimCert.small 2, 3, 13410793418876),
      (PrimCert.small 7, 1, 113916073672),
      (PrimCert.small 53, 1, 532893442637),
      (PrimCert.pock 15031 2 [
        (PrimCert.small 167, 1, 971)
      ], 1, 11249781131395)
    ], 1, 27797976177284775602142)
  ]

private lemma cert_11_ok : checkCert 480 cert_11_data = true := by decide +kernel

private lemma prime_11_val : prime 11 = 31 :=
  nthPrime_eq 11 31 (by decide) (by decide)

private lemma x_11_val : x 11 = 40999294770610176000000 := by
  unfold x
  rw [prime_11_val, primorial_p11]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_11 : (¬ ∃ p : ℕ, p.Prime ∧ x 11 + 1 < p ∧ p < x 11 + (prime 11 / 2 + 1) ^ 2) →
    (a 11).Prime := by
  intro hno
  have hp : (40999294770610176000047 : ℕ).Prime := cert_prime cert_11_data cert_11_ok
  rw [x_11_val, prime_11_val] at hno
  exact False.elim (hno ⟨40999294770610176000047, hp, by omega, by omega⟩)

private def cert_12_data : PrimCert :=
  PrimCert.pock 1854768736099424576471040000067 3 [
    (PrimCert.small 2, 1, 927384368049712288235520000033),
    (PrimCert.small 3, 1, 404686885365318337787354084887),
    (PrimCert.small 11, 1, 754728214462107445360019530025),
    (PrimCert.pock 4147747 2 [
      (PrimCert.small 2, 1, 2073873),
      (PrimCert.small 3, 1, 3613969),
      (PrimCert.pock 659 2 [
        (PrimCert.small 47, 1, 308)
      ], 1, 4023554)
    ], 1, 97160779575869964034134797352),
    (PrimCert.pock 9962497 7 [
      (PrimCert.small 2, 10, 4981248),
      (PrimCert.small 3, 2, 6517930)
    ], 1, 1797097933840916875703531389428)
  ]

private lemma cert_12_ok : checkCert 480 cert_12_data = true := by decide +kernel

private lemma prime_12_val : prime 12 = 37 :=
  nthPrime_eq 12 37 (by decide) (by decide)

private lemma x_12_val : x 12 = 1854768736099424576471040000000 := by
  unfold x
  rw [prime_12_val, primorial_p12]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_12 : (¬ ∃ p : ℕ, p.Prime ∧ x 12 + 1 < p ∧ p < x 12 + (prime 12 / 2 + 1) ^ 2) →
    (a 12).Prime := by
  intro hno
  have hp : (1854768736099424576471040000067 : ℕ).Prime := cert_prime cert_12_data cert_12_ok
  rw [x_12_val, prime_12_val] at hno
  exact False.elim (hno ⟨1854768736099424576471040000067, hp, by omega, by omega⟩)

private def cert_13_data : PrimCert :=
  PrimCert.pock 109950690675973888893203251200000023 5 [
    (PrimCert.small 2, 1, 54975345337986944446601625600000011),
    (PrimCert.small 11, 1, 82948084389766220213756516494941458),
    (PrimCert.small 53, 1, 81897627857391853049499636906747685),
    (PrimCert.pock 47277677 2 [
      (PrimCert.small 2, 2, 23638838),
      (PrimCert.small 47, 1, 31282655),
      (PrimCert.pock 251477 2 [
        (PrimCert.small 2, 2, 125738),
        (PrimCert.pock 62869 2 [
          (PrimCert.small 13, 2, 47311),
          (PrimCert.small 31, 1, 36979)
        ], 1, 117356)
      ], 1, 20917455)
    ], 1, 80960663320738218700240913290436906),
    (PrimCert.pock 42893793361 14 [
      (PrimCert.small 2, 4, 21446896680),
      (PrimCert.small 3, 2, 28484275049),
      (PrimCert.small 5, 1, 40709649045),
      (PrimCert.small 11, 2, 18952640524),
      (PrimCert.small 109, 1, 6414845259)
    ], 1, 70115545779441584473610639920568952)
  ]

private lemma cert_13_ok : checkCert 480 cert_13_data = true := by decide +kernel

private lemma prime_13_val : prime 13 = 41 :=
  nthPrime_eq 13 41 (by decide) (by decide)

private lemma x_13_val : x 13 = 109950690675973888893203251200000000 := by
  unfold x
  rw [prime_13_val, primorial_p13]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_13 : (¬ ∃ p : ℕ, p.Prime ∧ x 13 + 1 < p ∧ p < x 13 + (prime 13 / 2 + 1) ^ 2) →
    (a 13).Prime := by
  intro hno
  have hp : (109950690675973888893203251200000023 : ℕ).Prime := cert_prime cert_13_data cert_13_ok
  rw [x_13_val, prime_13_val] at hno
  exact False.elim (hno ⟨109950690675973888893203251200000023, hp, by omega, by omega⟩)

private def cert_14_data : PrimCert :=
  PrimCert.pock 4617929008390903333514536550400000041 7 [
    (PrimCert.small 2, 3, 2308964504195451666757268275200000020),
    (PrimCert.small 5, 1, 1897158714124647389865681470238392599),
    (PrimCert.pock 2312848129 13 [
      (PrimCert.small 2, 8, 1156424064),
      (PrimCert.small 3, 1, 331047706),
      (PrimCert.small 349, 1, 1643482068)
    ], 1, 3913764139540308625368532606206693267),
    (PrimCert.pock 156699927739 2 [
      (PrimCert.small 2, 1, 78349963869),
      (PrimCert.small 3, 2, 135564529786),
      (PrimCert.small 43, 1, 141429549125),
      (PrimCert.pock 202454687 5 [
        (PrimCert.small 2, 1, 101227343),
        (PrimCert.small 7, 1, 54770905),
        (PrimCert.pock 14461049 3 [
          (PrimCert.small 2, 3, 7230524),
          (PrimCert.small 7, 1, 9862359),
          (PrimCert.pock 258233 3 [
            (PrimCert.small 2, 3, 129116),
            (PrimCert.small 13, 2, 253009)
          ], 1, 10513193)
        ], 1, 179460135)
      ], 1, 120444992890)
    ], 1, 2555271853555194455502847204454344326)
  ]

private lemma cert_14_ok : checkCert 480 cert_14_data = true := by decide +kernel

private lemma prime_14_val : prime 14 = 43 :=
  nthPrime_eq 14 43 (by decide) (by decide)

private lemma x_14_val : x 14 = 4617929008390903333514536550400000000 := by
  unfold x
  rw [prime_14_val, primorial_p14]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_14 : (¬ ∃ p : ℕ, p.Prime ∧ x 14 + 1 < p ∧ p < x 14 + (prime 14 / 2 + 1) ^ 2) →
    (a 14).Prime := by
  intro hno
  have hp : (4617929008390903333514536550400000041 : ℕ).Prime := cert_prime cert_14_data cert_14_ok
  rw [x_14_val, prime_14_val] at hno
  exact False.elim (hno ⟨4617929008390903333514536550400000041, hp, by omega, by omega⟩)

private def cert_15_data : PrimCert :=
  PrimCert.pock 420600974084243475616503989010432000000031 3 [
    (PrimCert.small 2, 1, 210300487042121737808251994505216000000015),
    (PrimCert.small 3, 1, 257899918924675738311303071881349467099610),
    (PrimCert.small 5, 1, 317070198313869529100892513529501296445768),
    (PrimCert.small 43, 1, 21289153105352295123734213270887789047107),
    (PrimCert.small 97, 1, 213193561797300300480717436037942441642914),
    (PrimCert.pock 601 2 [
      (PrimCert.small 5, 2, 251)
    ], 1, 77213852184561209844516402093962033623246),
    (PrimCert.pock 5791 2 [
      (PrimCert.small 193, 1, 4930)
    ], 1, 288639272705633707711992789966470041908572),
    (PrimCert.pock 25340304188803 2 [
      (PrimCert.small 2, 1, 12670152094401),
      (PrimCert.small 3, 1, 19950323359606),
      (PrimCert.pock 5147 2 [
        (PrimCert.small 83, 1, 3958)
      ], 1, 7780851896076),
      (PrimCert.pock 820552561 17 [
        (PrimCert.small 2, 4, 410276280),
        (PrimCert.small 3, 1, 32521680),
        (PrimCert.small 5, 1, 180407784),
        (PrimCert.small 131, 1, 174743319)
      ], 1, 7602101119269)
    ], 1, 312173975550913234810680455037417822362378)
  ]

private lemma cert_15_ok : checkCert 480 cert_15_data = true := by decide +kernel

private lemma prime_15_val : prime 15 = 47 :=
  nthPrime_eq 15 47 (by decide) (by decide)

private lemma x_15_val : x 15 = 420600974084243475616503989010432000000000 := by
  unfold x
  rw [prime_15_val, primorial_p15]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_15 : (¬ ∃ p : ℕ, p.Prime ∧ x 15 + 1 < p ∧ p < x 15 + (prime 15 / 2 + 1) ^ 2) →
    (a 15).Prime := by
  intro hno
  have hp : (420600974084243475616503989010432000000031 : ℕ).Prime := cert_prime cert_15_data cert_15_ok
  rw [x_15_val, prime_15_val] at hno
  exact False.elim (hno ⟨420600974084243475616503989010432000000031, hp, by omega, by omega⟩)

private def cert_16_data : PrimCert :=
  PrimCert.pock 131175012912718250806592304873426282086400000000157 2 [
    (PrimCert.small 2, 2, 65587506456359125403296152436713141043200000000078),
    (PrimCert.small 3, 1, 23213843732715849120241608264943533025022942167766),
    (PrimCert.small 13, 1, 65216687688131210270111421828159941937724490758796),
    (PrimCert.small 277, 1, 108205453400844459780333608488309490409558973141573),
    (PrimCert.pock 967 2 [
      (PrimCert.small 7, 1, 488),
      (PrimCert.small 23, 1, 874)
    ], 1, 58953229982495898539835907941511323997639496255530),
    (PrimCert.pock 2222023 6 [
      (PrimCert.small 2, 1, 1111011),
      (PrimCert.small 3, 1, 1859387),
      (PrimCert.small 11, 1, 181091),
      (PrimCert.small 131, 1, 1859203)
    ], 1, 106738369404114179218798741375346699263098366071123),
    (PrimCert.pock 1412770845787156899687186351473090893 2 [
      (PrimCert.small 2, 2, 706385422893578449843593175736545446),
      (PrimCert.small 3, 1, 1036527729944465878707369065001655808),
      (PrimCert.small 37, 1, 247773644622381833132708101850963800),
      (PrimCert.pock 1231 2 [
        (PrimCert.small 41, 1, 981)
      ], 1, 459629008738062100233773062332120653),
      (PrimCert.pock 883182569 3 [
        (PrimCert.small 2, 3, 441591284),
        (PrimCert.pock 859 2 [
          (PrimCert.small 11, 1, 500),
          (PrimCert.small 13, 1, 780)
        ], 1, 490569470),
        (PrimCert.pock 128519 23 [
          (PrimCert.small 2, 1, 64259),
          (PrimCert.small 13, 1, 67305),
          (PrimCert.pock 4943 2 [
            (PrimCert.small 353, 1, 3782)
          ], 1, 122630)
        ], 1, 540863151)
      ], 1, 691719245159798428175562786853979553),
      (PrimCert.pock 2926713508622809701787 2 [
        (PrimCert.small 2, 1, 1463356754311404850893),
        (PrimCert.small 3, 2, 407233898904574815159),
        (PrimCert.pock 1093894829 2 [
          (PrimCert.small 2, 2, 546947414),
          (PrimCert.small 13, 1, 656256876),
          (PrimCert.small 19, 1, 682339246),
          (PrimCert.small 433, 1, 257647780)
        ], 1, 2036874090790978572624),
        (PrimCert.pock 148638781913 3 [
          (PrimCert.small 2, 3, 74319390956),
          (PrimCert.small 37, 1, 71064779237),
          (PrimCert.pock 502158047 5 [
            (PrimCert.small 2, 1, 251079023),
            (PrimCert.small 13, 1, 406419108),
            (PrimCert.pock 19313771 2 [
              (PrimCert.small 2, 1, 9656885),
              (PrimCert.small 5, 1, 3722300),
              (PrimCert.small 7, 1, 19083090),
              (PrimCert.pock 275911 23 [
                (PrimCert.small 2, 1, 137955),
                (PrimCert.small 3, 1, 119136),
                (PrimCert.small 5, 1, 228540),
                (PrimCert.small 17, 1, 218667),
                (PrimCert.pock 541 2 [
                  (PrimCert.small 3, 3, 317)
                ], 1, 110602)
              ], 1, 12158357)
            ], 1, 89502889)
          ], 1, 124284452472)
        ], 1, 574140093067274193736)
      ], 1, 307272662474276996142341029688022439)
    ], 1, 36382312508039673013515805512775571532434320817701)
  ]

private lemma cert_16_ok : checkCert 480 cert_16_data = true := by decide +kernel

private lemma prime_16_val : prime 16 = 53 :=
  nthPrime_eq 16 53 (by decide) (by decide)

private lemma x_16_val : x 16 = 131175012912718250806592304873426282086400000000000 := by
  unfold x
  rw [prime_16_val, primorial_p16]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_16 : (¬ ∃ p : ℕ, p.Prime ∧ x 16 + 1 < p ∧ p < x 16 + (prime 16 / 2 + 1) ^ 2) →
    (a 16).Prime := by
  intro hno
  have hp : (131175012912718250806592304873426282086400000000157 : ℕ).Prime := cert_prime cert_16_data cert_16_ok
  rw [x_16_val, prime_16_val] at hno
  exact False.elim (hno ⟨131175012912718250806592304873426282086400000000157, hp, by omega, by omega⟩)

private def cert_17_data : PrimCert :=
  PrimCert.pock 72127095056108748061547940676488545036232818688000000000409 7 [
    (PrimCert.small 2, 3, 36063547528054374030773970338244272518116409344000000000204),
    (PrimCert.small 3, 1, 61620734876643060014549840606837354476836734689673807766107),
    (PrimCert.small 17, 1, 56434517155336324926300569113893683185150721354341202781990),
    (PrimCert.pock 547 2 [
      (PrimCert.small 7, 1, 253),
      (PrimCert.small 13, 1, 532)
    ], 1, 15239145692824043788695162166507308803908637156956375621197),
    (PrimCert.pock 2131 2 [
      (PrimCert.small 71, 1, 183)
    ], 1, 5694682779750304805169982991631532956974572915336674956187),
    (PrimCert.pock 2926828757625706181 3 [
      (PrimCert.small 2, 2, 1463414378812853090),
      (PrimCert.small 5, 1, 681841740377208525),
      (PrimCert.small 13, 1, 312388709037016406),
      (PrimCert.small 131, 1, 1689813001493363336),
      (PrimCert.pock 85931554833403 5 [
        (PrimCert.small 2, 1, 42965777416701),
        (PrimCert.small 3, 1, 14426529242375),
        (PrimCert.small 23, 1, 54968341439924),
        (PrimCert.small 229, 1, 66811581314233),
        (PrimCert.pock 4969 2 [
          (PrimCert.small 3, 3, 1718),
          (PrimCert.small 23, 1, 4653)
        ], 1, 68927468372)
      ], 1, 2541516602295091629)
    ], 1, 54438987433755840524708374429571610753534828167584890025906),
    (PrimCert.pock 51816752193422896758711829879253 2 [
      (PrimCert.small 2, 2, 25908376096711448379355914939626),
      (PrimCert.pock 607 2 [
        (PrimCert.small 101, 1, 106)
      ], 1, 21331514574608713950466287303887),
      (PrimCert.pock 35796263 5 [
        (PrimCert.small 2, 1, 17898131),
        (PrimCert.pock 1367 2 [
          (PrimCert.pock 683 3 [
            (PrimCert.small 31, 1, 152)
          ], 1, 456)
        ], 1, 10972714),
        (PrimCert.pock 13093 2 [
          (PrimCert.pock 1091 2 [
            (PrimCert.small 109, 1, 369)
          ], 1, 3095)
        ], 1, 10599874)
      ], 1, 3190580657670339520055899476642),
      (PrimCert.pock 932893223 5 [
        (PrimCert.small 2, 1, 466446611),
        (PrimCert.small 521, 1, 614379548),
        (PrimCert.pock 895291 2 [
          (PrimCert.small 2, 1, 447645),
          (PrimCert.small 3, 1, 441922),
          (PrimCert.small 5, 1, 201498),
          (PrimCert.small 11, 1, 795838),
          (PrimCert.pock 2713 2 [
            (PrimCert.small 113, 1, 118)
          ], 1, 246131)
        ], 1, 137656903)
      ], 1, 50363212159021611180819710330767)
    ], 1, 20355602263830343921952209676009624217273316166069067707993)
  ]

private lemma cert_17_ok : checkCert 480 cert_17_data = true := by decide +kernel

private lemma prime_17_val : prime 17 = 59 :=
  nthPrime_eq 17 59 (by decide) (by decide)

private lemma x_17_val : x 17 = 72127095056108748061547940676488545036232818688000000000000 := by
  unfold x
  rw [prime_17_val, primorial_p17]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_17 : (¬ ∃ p : ℕ, p.Prime ∧ x 17 + 1 < p ∧ p < x 17 + (prime 17 / 2 + 1) ^ 2) →
    (a 17).Prime := by
  intro hno
  have hp : (72127095056108748061547940676488545036232818688000000000409 : ℕ).Prime := cert_prime cert_17_data cert_17_ok
  rw [x_17_val, prime_17_val] at hno
  exact False.elim (hno ⟨72127095056108748061547940676488545036232818688000000000409, hp, by omega, by omega⟩)

private def cert_18_data : PrimCert :=
  PrimCert.pock 4327625703366524883692876440589312702173969121280000000000031 6 [
    (PrimCert.small 2, 1, 2163812851683262441846438220294656351086984560640000000000015),
    (PrimCert.small 3, 1, 546042226217628331047532046866127773681228451771167445458887),
    (PrimCert.small 5, 1, 1492020627508723632400400985746859811723774247669503359139223),
    (PrimCert.pock 82007 2 [
      (PrimCert.small 313, 1, 29922)
    ], 1, 2764215344970949545272916164526901410707280087754185858628744),
    (PrimCert.pock 49514191 3 [
      (PrimCert.small 2, 1, 24757095),
      (PrimCert.small 3, 1, 26936391),
      (PrimCert.small 5, 1, 20992124),
      (PrimCert.small 11, 1, 45161549),
      (PrimCert.small 19, 1, 14823185),
      (PrimCert.small 53, 1, 8145105)
    ], 1, 1692911222922130007972791982247020491100433816796975165602806),
    (PrimCert.pock 35526123769656247252793662138411137469557815273 3 [
      (PrimCert.small 2, 3, 17763061884828123626396831069205568734778907636),
      (PrimCert.pock 4792127997674977 5 [
        (PrimCert.small 2, 5, 2396063998837488),
        (PrimCert.small 3, 1, 4742380470430839),
        (PrimCert.small 7, 1, 921539586663042),
        (PrimCert.small 43, 1, 2881789209473277),
        (PrimCert.pock 2213 2 [
          (PrimCert.small 79, 1, 608)
        ], 1, 512969532650612),
        (PrimCert.pock 74939237 2 [
          (PrimCert.small 2, 2, 37469618),
          (PrimCert.pock 18734809 13 [
            (PrimCert.small 2, 3, 9367404),
            (PrimCert.small 3, 1, 14359095),
            (PrimCert.small 61, 1, 3208993),
            (PrimCert.small 67, 1, 16819076)
          ], 1, 34971644)
        ], 1, 1879017061180873)
      ], 1, 30858364604712301643529846072731696013362924746),
      (PrimCert.pock 926679227550178422670597749917 2 [
        (PrimCert.small 2, 2, 463339613775089211335298874958),
        (PrimCert.small 71, 1, 828158197493718999375117240407),
        (PrimCert.pock 3262955026585135291093654049 3 [
          (PrimCert.small 2, 5, 1631477513292567645546827024),
          (PrimCert.small 13, 1, 2006216965836744543148718620),
          (PrimCert.small 167, 1, 2779212832744828871358481668),
          (PrimCert.pock 21341 2 [
            (PrimCert.small 11, 1, 7465),
            (PrimCert.small 97, 1, 8649)
          ], 1, 476790024075385246402630810),
          (PrimCert.pock 2200830116393327999 13 [
            (PrimCert.small 2, 1, 1100415058196663999),
            (PrimCert.small 349, 1, 37380475005548279),
            (PrimCert.pock 13522247 5 [
              (PrimCert.small 2, 1, 6761123),
              (PrimCert.pock 6761123 2 [
                (PrimCert.small 2, 1, 3380561),
                (PrimCert.pock 3380561 6 [
                  (PrimCert.small 2, 4, 1690280),
                  (PrimCert.small 5, 1, 1100127),
                  (PrimCert.pock 42257 2 [
                    (PrimCert.small 19, 1, 22972),
                    (PrimCert.small 139, 1, 36004)
                  ], 1, 2921382)
                ], 1, 2253708)
              ], 1, 563427)
            ], 1, 414455700995372092)
          ], 1, 1745720567299283551671477851)
        ], 1, 571231164303758605907573809033)
      ], 1, 14702945262897315045454907271843769710561781855)
    ], 1, 291611465793016138808141657539048438785267422914322546985407)
  ]

private lemma cert_18_ok : checkCert 480 cert_18_data = true := by decide +kernel

private lemma prime_18_val : prime 18 = 61 :=
  nthPrime_eq 18 61 (by decide) (by decide)

private lemma x_18_val : x 18 = 4327625703366524883692876440589312702173969121280000000000000 := by
  unfold x
  rw [prime_18_val, primorial_p18]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_18 : (¬ ∃ p : ℕ, p.Prime ∧ x 18 + 1 < p ∧ p < x 18 + (prime 18 / 2 + 1) ^ 2) →
    (a 18).Prime := by
  intro hno
  have hp : (4327625703366524883692876440589312702173969121280000000000031 : ℕ).Prime := cert_prime cert_18_data cert_18_ok
  rw [x_18_val, prime_18_val] at hno
  exact False.elim (hno ⟨4327625703366524883692876440589312702173969121280000000000031, hp, by omega, by omega⟩)

private def cert_19_data : PrimCert :=
  PrimCert.pock 4641081518632318859492593303493155822657704661332315340800000000000151 14 [
    (PrimCert.small 2, 1, 2320540759316159429746296651746577911328852330666157670400000000000075),
    (PrimCert.small 3, 1, 593848679993009931364447315807672956816119589299136698330305730997938),
    (PrimCert.small 5, 2, 2660579644030061748364051849642885454478351937302667355707166384309196),
    (PrimCert.pock 5297 2 [
      (PrimCert.small 331, 1, 43)
    ], 1, 1112320244283322564791879871873769571077935148227945757130645644747836),
    (PrimCert.pock 5841144696535546988223010891061803313394631755499736128374551633 3 [
      (PrimCert.small 2, 4, 2920572348267773494111505445530901656697315877749868064187275816),
      (PrimCert.pock 602385764146706569 11 [
        (PrimCert.small 2, 3, 301192882073353284),
        (PrimCert.small 3, 1, 225088157354507392),
        (PrimCert.small 7, 1, 559182538176796111),
        (PrimCert.pock 3585629548492301 2 [
          (PrimCert.small 2, 2, 1792814774246150),
          (PrimCert.small 5, 2, 3566907580703885),
          (PrimCert.small 79, 1, 429232306472849),
          (PrimCert.small 401, 1, 2204817571872133),
          (PrimCert.small 499, 1, 1028299605593633)
        ], 1, 576252319818616787)
      ], 1, 2573400569646306462984677099211028753131013816522948569130662370),
      (PrimCert.pock 606042780660004491318107189275297870044538333 5 [
        (PrimCert.small 2, 2, 303021390330002245659053594637648935022269166),
        (PrimCert.small 3, 2, 66528618479350692158589793367740738359777703),
        (PrimCert.small 7, 1, 74867409280495337337447186774648548213813204),
        (PrimCert.pock 18917 2 [
          (PrimCert.pock 4729 2 [
            (PrimCert.small 197, 1, 1385)
          ], 1, 8828)
        ], 1, 36866873282282519942400206407160830558416259),
        (PrimCert.pock 107161771 2 [
          (PrimCert.small 2, 1, 53580885),
          (PrimCert.small 3, 1, 100998293),
          (PrimCert.small 5, 1, 35069690),
          (PrimCert.pock 3572059 2 [
            (PrimCert.small 2, 1, 1786029),
            (PrimCert.small 3, 1, 2797937),
            (PrimCert.small 7, 1, 90665),
            (PrimCert.pock 85049 2 [
              (PrimCert.pock 10631 2 [
                (PrimCert.pock 1063 2 [
                  (PrimCert.small 59, 1, 384)
                ], 1, 5965)
              ], 1, 65371)
            ], 1, 2380880)
          ], 1, 52559447)
        ], 1, 447271603988731561498215120385022996267332261),
        (PrimCert.pock 12805592461 11 [
          (PrimCert.small 2, 2, 6402796230),
          (PrimCert.small 3, 1, 6935067275),
          (PrimCert.small 5, 1, 5529685165),
          (PrimCert.small 59, 1, 10328071403),
          (PrimCert.small 193, 1, 9945572549)
        ], 1, 476170112824297190597479347056810762939164481)
      ], 1, 3078454741335290933418365991287453263149402969830802589313693841)
    ], 1, 2852760089972721991678463784383856077776466492172220231106353082340282)
  ]

private lemma cert_19_ok : checkCert 480 cert_19_data = true := by decide +kernel

private lemma prime_19_val : prime 19 = 67 :=
  nthPrime_eq 19 67 (by decide) (by decide)

private lemma x_19_val : x 19 = 4641081518632318859492593303493155822657704661332315340800000000000000 := by
  unfold x
  rw [prime_19_val, primorial_p19]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_19 : (¬ ∃ p : ℕ, p.Prime ∧ x 19 + 1 < p ∧ p < x 19 + (prime 19 / 2 + 1) ^ 2) →
    (a 19).Prime := by
  intro hno
  have hp : (4641081518632318859492593303493155822657704661332315340800000000000151 : ℕ).Prime := cert_prime cert_19_data cert_19_ok
  rw [x_19_val, prime_19_val] at hno
  exact False.elim (hno ⟨4641081518632318859492593303493155822657704661332315340800000000000151, hp, by omega, by omega⟩)

private def cert_20_data : PrimCert :=
  PrimCert.pock 1524316813979598806211747344599292098393696518967985650532352000000000000109 2 [
    (PrimCert.small 2, 2, 762158406989799403105873672299646049196848259483992825266176000000000000054),
    (PrimCert.small 3, 3, 1088225539527134479537594513034165717404685564174293264003995484813556093933),
    (PrimCert.small 179, 1, 390262036769437752486911294928650553699053409875533497294626813621501079114),
    (PrimCert.small 229, 1, 81638672859239920245235473991712541805238303621921279638549820850043118309),
    (PrimCert.pock 10477 2 [
      (PrimCert.small 3, 3, 3253),
      (PrimCert.small 97, 1, 278)
    ], 1, 592393621387577097315001021075822560723006485359939249533286588782485180670),
    (PrimCert.pock 27355969 17 [
      (PrimCert.small 2, 6, 13677984),
      (PrimCert.small 3, 5, 10986821)
    ], 1, 401683189969339279054071593811145297307811108815507005589564213334626192415),
    (PrimCert.pock 10336740117032132682049 17 [
      (PrimCert.small 2, 6, 5168370058516066341024),
      (PrimCert.small 3, 2, 8951521098142816342209),
      (PrimCert.small 73, 1, 1352065824460452393074),
      (PrimCert.pock 245831909175992501 2 [
        (PrimCert.small 2, 2, 122915954587996250),
        (PrimCert.small 5, 4, 243744730876320241),
        (PrimCert.pock 2591 2 [
          (PrimCert.small 7, 1, 2481),
          (PrimCert.small 37, 1, 2313)
        ], 1, 38402773682066555),
        (PrimCert.pock 37951664867 2 [
          (PrimCert.small 2, 1, 18975832433),
          (PrimCert.pock 3257 2 [
            (PrimCert.small 11, 1, 454),
            (PrimCert.small 37, 1, 2130)
          ], 1, 27284766295),
          (PrimCert.pock 5826169 7 [
            (PrimCert.small 2, 3, 2913084),
            (PrimCert.small 3, 9, 5358597)
          ], 1, 22754580200)
        ], 1, 201403566863646098)
      ], 1, 4853464284320607423232)
    ], 1, 614098472145822032871300796842251037330520997500606147229757880830643873254)
  ]

private lemma cert_20_ok : checkCert 480 cert_20_data = true := by decide +kernel

private lemma prime_20_val : prime 20 = 71 :=
  nthPrime_eq 20 71 (by decide) (by decide)

private lemma x_20_val : x 20 = 1524316813979598806211747344599292098393696518967985650532352000000000000000 := by
  unfold x
  rw [prime_20_val, primorial_p20]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_20 : (¬ ∃ p : ℕ, p.Prime ∧ x 20 + 1 < p ∧ p < x 20 + (prime 20 / 2 + 1) ^ 2) →
    (a 20).Prime := by
  intro hno
  have hp : (1524316813979598806211747344599292098393696518967985650532352000000000000109 : ℕ).Prime := cert_prime cert_20_data cert_20_ok
  rw [x_20_val, prime_20_val] at hno
  exact False.elim (hno ⟨1524316813979598806211747344599292098393696518967985650532352000000000000109, hp, by omega, by omega⟩)

private def cert_21_data : PrimCert :=
  PrimCert.pock 109750810606531114047245808811149031084346149365694966838329344000000000000199 3 [
    (PrimCert.small 2, 1, 54875405303265557023622904405574515542173074682847483419164672000000000000099),
    (PrimCert.small 3, 2, 101592199548940740444794098182272689534702601233103510831281443111725638087804),
    (PrimCert.small 11, 1, 82832869986903997908166395570164684851026409516537587737392135316872077112889),
    (PrimCert.small 37, 1, 31426827025462089960201867602680754316155139260085639847610442084348311413941),
    (PrimCert.pock 2411 2 [
      (PrimCert.small 241, 1, 971)
    ], 1, 4097279994976789412248393104609159646339913137746472893527878240219614498111),
    (PrimCert.pock 177931899208717 2 [
      (PrimCert.small 2, 2, 88965949604358),
      (PrimCert.small 3, 1, 72054611946149),
      (PrimCert.pock 16481 3 [
        (PrimCert.small 2, 5, 8240),
        (PrimCert.small 103, 1, 475)
      ], 1, 37503419384393),
      (PrimCert.pock 899681953 10 [
        (PrimCert.small 2, 5, 449840976),
        (PrimCert.small 3, 1, 788956928),
        (PrimCert.small 13, 1, 261141826),
        (PrimCert.pock 720899 2 [
          (PrimCert.small 2, 1, 360449),
          (PrimCert.small 19, 1, 467188),
          (PrimCert.small 61, 1, 421174)
        ], 1, 87771435)
      ], 1, 155694016630110)
    ], 1, 65714287973392313794804440784277703062602169583115147615870330042861261553290),
    (PrimCert.pock 353529109849998993107823083 2 [
      (PrimCert.small 2, 1, 176764554924999496553911541),
      (PrimCert.small 167, 1, 221369489998107424185074259),
      (PrimCert.pock 1058470388772452075173123 3 [
        (PrimCert.small 2, 1, 529235194386226037586561),
        (PrimCert.small 3, 3, 980560304129011475172971),
        (PrimCert.small 137, 1, 908238991005791465885714),
        (PrimCert.small 317, 1, 965176794248703100335383),
        (PrimCert.small 487, 1, 288007967249764082935946),
        (PrimCert.pock 2587183 3 [
          (PrimCert.small 2, 1, 1293591),
          (PrimCert.small 3, 1, 1624630),
          (PrimCert.small 13, 1, 2084295),
          (PrimCert.small 41, 1, 1459324)
        ], 1, 489636514610180475985049)
      ], 1, 352147216178993244833664111)
    ], 1, 89328282219277941752563342625911123812361448133992648514124159397847866283753)
  ]

private lemma cert_21_ok : checkCert 480 cert_21_data = true := by decide +kernel

private lemma prime_21_val : prime 21 = 73 :=
  nthPrime_eq 21 73 (by decide) (by decide)

private lemma x_21_val : x 21 = 109750810606531114047245808811149031084346149365694966838329344000000000000000 := by
  unfold x
  rw [prime_21_val, primorial_p21]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_21 : (¬ ∃ p : ℕ, p.Prime ∧ x 21 + 1 < p ∧ p < x 21 + (prime 21 / 2 + 1) ^ 2) →
    (a 21).Prime := by
  intro hno
  have hp : (109750810606531114047245808811149031084346149365694966838329344000000000000199 : ℕ).Prime := cert_prime cert_21_data cert_21_ok
  rw [x_21_val, prime_21_val] at hno
  exact False.elim (hno ⟨109750810606531114047245808811149031084346149365694966838329344000000000000199, hp, by omega, by omega⟩)

private def cert_22_data : PrimCert :=
  PrimCert.pock 278035108834491952374200462632195223836131498049515522896518347698995200000000000000191 7 [
    (PrimCert.small 2, 1, 139017554417245976187100231316097611918065749024757761448259173849497600000000000000095),
    (PrimCert.small 5, 1, 89978506655075626686442192944862794096147112105035929294277776659075320556604764509149),
    (PrimCert.small 19, 1, 139075043010774077267403037478255244594590269022489966706430452351522872865832161116583),
    (PrimCert.pock 1463342678076273433548423487537869599137534200260608015244833408942080000000000000001 41 [
      (PrimCert.small 2, 72, 731671339038136716774211743768934799568767100130304007622416704471040000000000000000),
      (PrimCert.small 3, 35, 1423339518656786442089832586854302806156414089551636044353146659944010015778889123980),
      (PrimCert.small 5, 16, 352626145077886071227785308466149751893391097326719462727243007942386889988807382236)
    ], 1, 128594142020252371065844745721222773359478909746032738891216987332810815760542097675459)
  ]

private lemma cert_22_ok : checkCert 480 cert_22_data = true := by decide +kernel

private lemma prime_22_val : prime 22 = 79 :=
  nthPrime_eq 22 79 (by decide) (by decide)

private lemma x_22_val : x 22 = 278035108834491952374200462632195223836131498049515522896518347698995200000000000000000 := by
  unfold x
  rw [prime_22_val, primorial_p22]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_22 : (¬ ∃ p : ℕ, p.Prime ∧ x 22 + 1 < p ∧ p < x 22 + (prime 22 / 2 + 1) ^ 2) →
    (a 22).Prime := by
  intro hno
  have hp : (278035108834491952374200462632195223836131498049515522896518347698995200000000000000191 : ℕ).Prime := cert_prime cert_22_data cert_22_ok
  rw [x_22_val, prime_22_val] at hno
  exact False.elim (hno ⟨278035108834491952374200462632195223836131498049515522896518347698995200000000000000191, hp, by omega, by omega⟩)

private def cert_23_data : PrimCert :=
  PrimCert.pock 147736735430295643813555157824243254137566832803590568246293989233338089472000000000000001487 5 [
    (PrimCert.small 2, 1, 73868367715147821906777578912121627068783416401795284123146994616669044736000000000000000743),
    (PrimCert.small 443, 1, 6567729053525094574230018814472150245731877866250701004228041997624008570679599230472717261),
    (PrimCert.pock 5382337 5 [
      (PrimCert.small 2, 6, 2691168),
      (PrimCert.small 3, 1, 4951516),
      (PrimCert.small 17, 2, 3274773)
    ], 1, 110094562134834783851641011214782638796704337588498584435892628431239392602234767935694083278),
    (PrimCert.pock 1962970188014081 3 [
      (PrimCert.small 2, 9, 981485094007040),
      (PrimCert.small 5, 1, 1117633515694548),
      (PrimCert.small 7, 3, 138288313977158),
      (PrimCert.small 41, 1, 370880816375403),
      (PrimCert.small 179, 1, 1810365130445997)
    ], 1, 108164501466157828033607825028459898629153776811684963566723511131800363918870111478389548748),
    (PrimCert.pock 2453675863590689 3 [
      (PrimCert.small 2, 5, 1226837931795344),
      (PrimCert.small 11, 1, 1681082345282012),
      (PrimCert.small 17, 1, 1528262077728380),
      (PrimCert.small 283, 1, 975062557159096),
      (PrimCert.pock 1448902529 3 [
        (PrimCert.small 2, 7, 724451264),
        (PrimCert.pock 11319551 11 [
          (PrimCert.small 2, 1, 5659775),
          (PrimCert.small 5, 2, 8299891),
          (PrimCert.small 11, 2, 2343515)
        ], 1, 1322260476)
      ], 1, 2349080800179361)
    ], 1, 129002915152270739737903158431018996529705224551128341144077077114042704933911352196017336562),
    (PrimCert.pock 3009097854927801074903099 2 [
      (PrimCert.small 2, 1, 1504548927463900537451549),
      (PrimCert.small 79, 1, 1111565743504898952440475),
      (PrimCert.pock 1907 2 [
        (PrimCert.pock 953 3 [
          (PrimCert.small 2, 3, 476),
          (PrimCert.small 17, 1, 441)
        ], 1, 636)
      ], 1, 2830892266707631523413900),
      (PrimCert.pock 22727 2 [
        (PrimCert.pock 1033 2 [
          (PrimCert.small 43, 1, 138)
        ], 1, 194)
      ], 1, 1583120871901717398392124),
      (PrimCert.pock 439426677329879 7 [
        (PrimCert.small 2, 1, 219713338664939),
        (PrimCert.small 7, 1, 412003425823103),
        (PrimCert.pock 3665023 5 [
          (PrimCert.small 2, 1, 1832511),
          (PrimCert.small 3, 1, 1805533),
          (PrimCert.pock 610837 6 [
            (PrimCert.small 2, 2, 305418),
            (PrimCert.small 3, 1, 121306),
            (PrimCert.small 109, 1, 444066)
          ], 1, 2120806)
        ], 1, 402363110842413)
      ], 1, 1373005651496678735148898)
    ], 1, 70870412780133639745896086287339599178289649979651604176259073588098629949279615266121475670)
  ]

private lemma cert_23_ok : checkCert 480 cert_23_data = true := by decide +kernel

private lemma prime_23_val : prime 23 = 83 :=
  nthPrime_eq 23 83 (by decide) (by decide)

private lemma x_23_val : x 23 = 147736735430295643813555157824243254137566832803590568246293989233338089472000000000000000000 := by
  unfold x
  rw [prime_23_val, primorial_p23]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_23 : (¬ ∃ p : ℕ, p.Prime ∧ x 23 + 1 < p ∧ p < x 23 + (prime 23 / 2 + 1) ^ 2) →
    (a 23).Prime := by
  intro hno
  have hp : (147736735430295643813555157824243254137566832803590568246293989233338089472000000000000001487 : ℕ).Prime := cert_prime cert_23_data cert_23_ok
  rw [x_23_val, prime_23_val] at hno
  exact False.elim (hno ⟨147736735430295643813555157824243254137566832803590568246293989233338089472000000000000001487, hp, by omega, by omega⟩)

private def cert_24_data : PrimCert :=
  PrimCert.pock 694523725020825051446420532149209597411955055040671457338706588955510775037065953280000000000000000107 2 [
    (PrimCert.small 2, 1, 347261862510412525723210266074604798705977527520335728669353294477755387518532976640000000000000000053),
    (PrimCert.pock 77743 2 [
      (PrimCert.pock 617 3 [
        (PrimCert.small 2, 3, 308),
        (PrimCert.small 11, 1, 144)
      ], 1, 70905)
    ], 1, 509614771106749185943903126319607599566235647161915490081985170002523835353497231318839177733892131377),
    (PrimCert.pock 41664863 5 [
      (PrimCert.small 2, 1, 20832431),
      (PrimCert.pock 4159 2 [
        (PrimCert.small 3, 3, 851),
        (PrimCert.small 11, 1, 3403)
      ], 1, 1141719)
    ], 1, 397011103530534952928101710975125020239495793495656084822123846038498156271012361438410092211374411537),
    (PrimCert.pock 369926393 6 [
      (PrimCert.small 2, 3, 184963196),
      (PrimCert.small 11, 1, 83124400),
      (PrimCert.small 17, 1, 21005008),
      (PrimCert.small 107, 1, 259723209)
    ], 1, 461445960442317910157023039873009592396313919930147772309239195458542034005325656191222042176516957262),
    (PrimCert.pock 74973714779 2 [
      (PrimCert.small 2, 1, 37486857389),
      (PrimCert.pock 577 5 [
        (PrimCert.small 2, 6, 288)
      ], 1, 11483133111),
      (PrimCert.pock 64968557 2 [
        (PrimCert.small 2, 2, 32484278),
        (PrimCert.pock 16242139 3 [
          (PrimCert.small 2, 1, 8121069),
          (PrimCert.small 3, 2, 2714769),
          (PrimCert.small 11, 1, 9493220),
          (PrimCert.pock 82031 2 [
            (PrimCert.pock 631 3 [
              (PrimCert.small 3, 2, 14),
              (PrimCert.small 7, 1, 445)
            ], 1, 18381)
          ], 1, 2955060)
        ], 1, 30318660)
      ], 1, 25374543003)
    ], 1, 382773008951286230874236087967448395066978075328252463260925918746637944338315380972362485822725578840),
    (PrimCert.pock 8141614217117089 26 [
      (PrimCert.small 2, 5, 4070807108558544),
      (PrimCert.small 3, 1, 6651341209287976),
      (PrimCert.pock 704069 2 [
        (PrimCert.small 2, 2, 352034),
        (PrimCert.pock 176017 5 [
          (PrimCert.small 2, 4, 88008),
          (PrimCert.small 3, 1, 159233),
          (PrimCert.small 19, 1, 81087)
        ], 1, 46938)
      ], 1, 5230998765641539),
      (PrimCert.pock 120454787 2 [
        (PrimCert.small 2, 1, 60227393),
        (PrimCert.small 401, 1, 55715179),
        (PrimCert.pock 150193 5 [
          (PrimCert.small 2, 4, 75096),
          (PrimCert.small 3, 2, 143022),
          (PrimCert.small 7, 1, 34957)
        ], 1, 31084009)
      ], 1, 1351039952529785)
    ], 1, 453655067896753988051941208551928520393246950095394485860056623709438356019970421162449220163158047601),
    (PrimCert.pock 19275008158819529 3 [
      (PrimCert.small 2, 3, 9637504079409764),
      (PrimCert.small 227, 1, 14131517082925910),
      (PrimCert.pock 1778263 3 [
        (PrimCert.small 2, 1, 889131),
        (PrimCert.small 3, 1, 1749776),
        (PrimCert.pock 296377 5 [
          (PrimCert.small 2, 3, 148188),
          (PrimCert.small 3, 1, 96475),
          (PrimCert.small 53, 1, 55936)
        ], 1, 354187)
      ], 1, 8274477857951086)
    ], 1, 220816788449402335682459891152525601170451567183557696545806864543227843995480317382229832469095375013)
  ]

private lemma cert_24_ok : checkCert 480 cert_24_data = true := by decide +kernel

private lemma prime_24_val : prime 24 = 89 :=
  nthPrime_eq 24 89 (by decide) (by decide)

private lemma x_24_val : x 24 = 694523725020825051446420532149209597411955055040671457338706588955510775037065953280000000000000000000 := by
  unfold x
  rw [prime_24_val, primorial_p24]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_24 : (¬ ∃ p : ℕ, p.Prime ∧ x 24 + 1 < p ∧ p < x 24 + (prime 24 / 2 + 1) ^ 2) →
    (a 24).Prime := by
  intro hno
  have hp : (694523725020825051446420532149209597411955055040671457338706588955510775037065953280000000000000000107 : ℕ).Prime := cert_prime cert_24_data cert_24_ok
  rw [x_24_val, prime_24_val] at hno
  exact False.elim (hno ⟨694523725020825051446420532149209597411955055040671457338706588955510775037065953280000000000000000107, hp, by omega, by omega⟩)

private def cert_25_data : PrimCert :=
  PrimCert.pock 41721936280667021214842775197740704647938666856859336935449248035545074425279071887258996965376000000000000000000761 3 [
    (PrimCert.small 2, 3, 20860968140333510607421387598870352323969333428429668467724624017772537212639535943629498482688000000000000000000380),
    (PrimCert.small 5, 1, 32301776867120692426968256823197672568164577346978197952679805924182010262134144581827286309483051518245695842244146),
    (PrimCert.small 19, 1, 13106461391327441786478894758917818465479654911885599726509036028750494339863843346760570286670817817875132906873008),
    (PrimCert.small 53, 1, 34737477729769752036671945280435810210007045537036140723205506048749654338307593650013814397193980184995253911581650),
    (PrimCert.pock 6781 2 [
      (PrimCert.small 113, 1, 4281)
    ], 1, 23273516500388692551622461252697546198516306921588640406002652317893628323762099092788005790888759316557100924392047),
    (PrimCert.pock 57421519787 2 [
      (PrimCert.small 2, 1, 28710759893),
      (PrimCert.small 17, 1, 1226296125),
      (PrimCert.pock 1688868229 2 [
        (PrimCert.small 2, 2, 844434114),
        (PrimCert.small 3, 1, 1683713307),
        (PrimCert.small 41, 1, 1661118931),
        (PrimCert.pock 1033 2 [
          (PrimCert.small 43, 1, 138)
        ], 1, 118007066)
      ], 1, 20149273584)
    ], 1, 4422163069611466191825714118570316103643128915206944654818888367188710801406168204161817467548534790732161237242719),
    (PrimCert.pock 7790103124469 3 [
      (PrimCert.small 2, 2, 3895051562234),
      (PrimCert.small 7, 1, 5003705752857),
      (PrimCert.pock 3011 2 [
        (PrimCert.small 7, 1, 666),
        (PrimCert.small 43, 1, 2328)
      ], 1, 4534942662785),
      (PrimCert.pock 92400521 3 [
        (PrimCert.small 2, 3, 46200260),
        (PrimCert.small 5, 1, 23658841),
        (PrimCert.pock 691 2 [
          (PrimCert.small 5, 1, 211),
          (PrimCert.small 23, 1, 404)
        ], 1, 54353848)
      ], 1, 2714592858920)
    ], 1, 33900578983316688577850310541457486953708572100439478791464136538218755633916879006018955925845951967423582050847477),
    (PrimCert.pock 45759659021191931 2 [
      (PrimCert.small 2, 1, 22879829510595965),
      (PrimCert.small 5, 1, 27942320209544966),
      (PrimCert.small 79, 1, 30176975882765276),
      (PrimCert.small 239, 1, 11347724946966722),
      (PrimCert.pock 316691 2 [
        (PrimCert.small 2, 1, 158345),
        (PrimCert.small 5, 1, 7816),
        (PrimCert.small 11, 1, 223092),
        (PrimCert.pock 2879 2 [
          (PrimCert.pock 1439 2 [
            (PrimCert.pock 719 2 [
              (PrimCert.small 359, 1, 240)
            ], 1, 480)
          ], 1, 960)
        ], 1, 250259)
      ], 1, 6356045003285262)
    ], 1, 36649156091595212114342489138919579011169325075399360544266944448196003717309088725066231407819915685024814866455304),
    (PrimCert.pock 7462435318287617608801351865103225750713299114813572404454128266549 6 [
      (PrimCert.small 2, 2, 3731217659143808804400675932551612875356649557406786202227064133274),
      (PrimCert.small 3, 1, 2013179975798816446027200014970410900202892661779442907207328133583),
      (PrimCert.pock 11843324593 10 [
        (PrimCert.small 2, 4, 5921662296),
        (PrimCert.small 3, 1, 5819770131),
        (PrimCert.small 11, 1, 5689960053),
        (PrimCert.pock 22430539 2 [
          (PrimCert.small 2, 1, 11215269),
          (PrimCert.small 3, 2, 20856971),
          (PrimCert.small 13, 1, 19535284),
          (PrimCert.pock 95857 2 [
            (PrimCert.pock 1997 2 [
              (PrimCert.small 499, 1, 932)
            ], 1, 47001)
          ], 1, 18001457)
        ], 1, 3949578239)
      ], 1, 4589446347776357610256079256302743490326135752845054455553666068507),
      (PrimCert.pock 21395511415912847 5 [
        (PrimCert.small 2, 1, 10697755707956423),
        (PrimCert.pock 16387213 5 [
          (PrimCert.small 2, 2, 8193606),
          (PrimCert.small 3, 1, 9477790),
          (PrimCert.small 311, 1, 4017364),
          (PrimCert.pock 4391 2 [
            (PrimCert.small 439, 1, 2335)
          ], 1, 3017609)
        ], 1, 20166341060368979),
        (PrimCert.pock 652811171 23 [
          (PrimCert.small 2, 1, 326405585),
          (PrimCert.small 5, 1, 542661210),
          (PrimCert.small 11, 1, 97851445),
          (PrimCert.small 29, 1, 343406668),
          (PrimCert.small 113, 1, 109271945)
        ], 1, 17691556665897537)
      ], 1, 7127044692167051718133339703494897858219203437596412003757693027214),
      (PrimCert.pock 2454160883486598556061403511972658529649 11 [
        (PrimCert.small 2, 4, 1227080441743299278030701755986329264824),
        (PrimCert.small 3, 2, 1080622397401182843515371376372020119430),
        (PrimCert.pock 18917 2 [
          (PrimCert.pock 4729 2 [
            (PrimCert.small 197, 1, 1385)
          ], 1, 8828)
        ], 1, 1362345937794728426392085293764979780744),
        (PrimCert.pock 9738787 2 [
          (PrimCert.small 2, 1, 4869393),
          (PrimCert.small 3, 1, 3595429),
          (PrimCert.small 71, 1, 7342537),
          (PrimCert.pock 22861 2 [
            (PrimCert.small 3, 2, 16488),
            (PrimCert.small 127, 1, 9978)
          ], 1, 1103575)
        ], 1, 728909696415655243197517911466841388157),
        (PrimCert.pock 766092989 2 [
          (PrimCert.small 2, 2, 383046494),
          (PrimCert.small 43, 1, 57760590),
          (PrimCert.small 83, 1, 741757065),
          (PrimCert.small 103, 1, 496629802)
        ], 1, 1175836971318975910772948642846286700895)
      ], 1, 6657387403142510548052400987294447791748560780665410221014473149664)
    ], 1, 30452961083326780647356009471877002609290985748792699796943977363291342073136686977447826924072103040967271685346114)
  ]

private lemma cert_25_ok : checkCert 480 cert_25_data = true := by decide +kernel

private lemma prime_25_val : prime 25 = 97 :=
  nthPrime_eq 25 97 (by decide) (by decide)

private lemma x_25_val : x 25 = 41721936280667021214842775197740704647938666856859336935449248035545074425279071887258996965376000000000000000000000 := by
  unfold x
  rw [prime_25_val, primorial_p25]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_25 : (¬ ∃ p : ℕ, p.Prime ∧ x 25 + 1 < p ∧ p < x 25 + (prime 25 / 2 + 1) ^ 2) →
    (a 25).Prime := by
  intro hno
  have hp : (41721936280667021214842775197740704647938666856859336935449248035545074425279071887258996965376000000000000000000761 : ℕ).Prime := cert_prime cert_25_data cert_25_ok
  rw [x_25_val, prime_25_val] at hno
  exact False.elim (hno ⟨41721936280667021214842775197740704647938666856859336935449248035545074425279071887258996965376000000000000000000761, hp, by omega, by omega⟩)

private def cert_26_data : PrimCert :=
  PrimCert.pock 40478622579503143982640460496848031649430094584524928694772860444085831207405755545018678855807795200000000000000000000547 5 [
    (PrimCert.small 2, 1, 20239311289751571991320230248424015824715047292262464347386430222042915603702877772509339427903897600000000000000000000273),
    (PrimCert.small 3, 1, 19755596796245726554280731068788943061422778906840473160162765999717721698423244421270690297414805818551931084637172552854),
    (PrimCert.small 7, 1, 27589366485983546394819898312922575517907035809514555671360216643553971141127022069640604076282877922635241004646752043921),
    (PrimCert.small 13, 1, 37985573228260252769077010647957387546501903415547436957071445106714224994523433306639948163501230796908228892774101315223),
    (PrimCert.small 227, 1, 8428526961544402980540397018183084460797447626665897713907687076766082205037548305007766668976141015640347739668096973294),
    (PrimCert.pock 827 2 [
      (PrimCert.small 59, 1, 453)
    ], 1, 16111883111040930579222868167609287159660162137446327913232370402195245765821175759128836300966484654465443859256774952283),
    (PrimCert.pock 55071741930037957 2 [
      (PrimCert.small 2, 2, 27535870965018978),
      (PrimCert.small 3, 2, 50213509901146301),
      (PrimCert.pock 8887 2 [
        (PrimCert.pock 1481 3 [
          (PrimCert.small 2, 3, 740),
          (PrimCert.small 37, 1, 788)
        ], 1, 6630)
      ], 1, 35388685272062592),
      (PrimCert.pock 20563 2 [
        (PrimCert.small 149, 1, 4583)
      ], 1, 39224984230749971)
    ], 1, 39458637331393480288046043540377761821085731742144224662913370530142102145422822945251133317506804617285391251936067444549),
    (PrimCert.pock 7170887394947754535188568964020072160354604555881685199766357834523374064655418728338734271800317 2 [
      (PrimCert.small 2, 2, 3585443697473877267594284482010036080177302277940842599883178917261687032327709364169367135900158),
      (PrimCert.small 3, 1, 6373093091656830964858845916433338792765520923581073116144368497151696076928839043469237503983994),
      (PrimCert.small 7, 1, 6050115595785816383853333471647573178714781141729888772992039304967461446576349529082366503958470),
      (PrimCert.small 23, 1, 171501547324913088108707767917415390377384159142458349561930971636648186832692751003585474066414),
      (PrimCert.pock 24254941 10 [
        (PrimCert.small 2, 2, 12127470),
        (PrimCert.small 3, 1, 11332142),
        (PrimCert.small 5, 1, 3774047),
        (PrimCert.pock 404249 3 [
          (PrimCert.small 2, 3, 202124),
          (PrimCert.small 13, 3, 169179)
        ], 1, 942229)
      ], 1, 2933605294739017824519588099509814778723924370269672424884711366816251104564018544660923541813360),
      (PrimCert.pock 2620018169 3 [
        (PrimCert.small 2, 3, 1310009084),
        (PrimCert.pock 327502271 13 [
          (PrimCert.small 2, 1, 163751135),
          (PrimCert.small 5, 1, 246317235),
          (PrimCert.pock 32750227 2 [
            (PrimCert.small 2, 1, 16375113),
            (PrimCert.small 3, 2, 11711641),
            (PrimCert.small 41, 1, 9272422),
            (PrimCert.small 199, 1, 19443390)
          ], 1, 222607953)
        ], 1, 1913491928)
      ], 1, 3254516041976459024805872775117268169327501620306694071429363700551099455650807111971072669768884),
      (PrimCert.pock 58406509837551292481719700419211705405879544536715920658806733132218277631297 5 [
        (PrimCert.small 2, 6, 29203254918775646240859850209605852702939772268357960329403366566109138815648),
        (PrimCert.small 3, 1, 54517514952199540198764885460791655427988515113175403363396967382441334803221),
        (PrimCert.pock 18646151729 3 [
          (PrimCert.small 2, 4, 9323075864),
          (PrimCert.small 73, 1, 1932861635),
          (PrimCert.small 389, 1, 17132200647)
        ], 1, 19707004702433899507879615164533197438918145266319891238662806778760137656180),
        (PrimCert.pock 59431281681641671 3 [
          (PrimCert.small 2, 1, 29715640840820835),
          (PrimCert.small 3, 2, 30221114939699926),
          (PrimCert.small 5, 1, 10291986893816308),
          (PrimCert.pock 129959 7 [
            (PrimCert.small 2, 1, 64979),
            (PrimCert.small 181, 1, 47334)
          ], 1, 57462876983747552),
          (PrimCert.pock 5081199257 3 [
            (PrimCert.small 2, 3, 2540599628),
            (PrimCert.small 7, 3, 506615613),
            (PrimCert.pock 1851749 2 [
              (PrimCert.small 2, 2, 925874),
              (PrimCert.pock 462937 5 [
                (PrimCert.small 2, 3, 231468),
                (PrimCert.small 3, 1, 158621),
                (PrimCert.pock 19289 2 [
                  (PrimCert.pock 2411 2 [
                    (PrimCert.small 241, 1, 971)
                  ], 1, 18230)
                ], 1, 75806)
              ], 1, 123450)
            ], 1, 3848188932)
          ], 1, 22274577698813841)
        ], 1, 14082044113026710138473025186059281587492639501487923517431141374455655369858),
        (PrimCert.pock 243377652929989813007233 5 [
          (PrimCert.small 2, 7, 121688826464994906503616),
          (PrimCert.small 3, 1, 78539650924233124262928),
          (PrimCert.pock 633795971171848471373 2 [
            (PrimCert.small 2, 2, 316897985585924235686),
            (PrimCert.pock 1621 2 [
              (PrimCert.small 3, 4, 61)
            ], 1, 449572522867371711109),
            (PrimCert.pock 97747682167157383 3 [
              (PrimCert.small 2, 1, 48873841083578691),
              (PrimCert.small 3, 2, 46994099027042940),
              (PrimCert.pock 3719 2 [
                (PrimCert.small 13, 2, 2448)
              ], 1, 56685260895388123),
              (PrimCert.pock 1460184669821 2 [
                (PrimCert.small 2, 2, 730092334910),
                (PrimCert.small 5, 1, 1200198950646),
                (PrimCert.pock 73009233491 6 [
                  (PrimCert.small 2, 1, 36504616745),
                  (PrimCert.small 5, 1, 26235796267),
                  (PrimCert.pock 23017 5 [
                    (PrimCert.small 2, 3, 11508),
                    (PrimCert.small 137, 1, 8314)
                  ], 1, 43930905026),
                  (PrimCert.pock 317197 2 [
                    (PrimCert.small 2, 2, 158598),
                    (PrimCert.small 3, 4, 200503),
                    (PrimCert.small 11, 1, 299724)
                  ], 1, 48786555209)
                ], 1, 179351047245)
              ], 1, 43591077145602906)
            ], 1, 131566730835127544479)
          ], 1, 208419085074811011497881)
        ], 1, 36674036882983214723872455955023105918825129602373899000967441243878165836256)
      ], 1, 1256341837053955629446872526263422460640483659444821299016999764886508148421436979033740489783410)
    ], 1, 33101229674665482480715285495172483106633641046684412825947330020310745768973568560601037166843747432986599021442274006340)
  ]

private lemma cert_26_ok : checkCert 480 cert_26_data = true := by decide +kernel

private lemma prime_26_val : prime 26 = 101 :=
  nthPrime_eq 26 101 (by decide) (by decide)

private lemma x_26_val : x 26 = 40478622579503143982640460496848031649430094584524928694772860444085831207405755545018678855807795200000000000000000000000 := by
  unfold x
  rw [prime_26_val, primorial_p26]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_26 : (¬ ∃ p : ℕ, p.Prime ∧ x 26 + 1 < p ∧ p < x 26 + (prime 26 / 2 + 1) ^ 2) →
    (a 26).Prime := by
  intro hno
  have hp : (40478622579503143982640460496848031649430094584524928694772860444085831207405755545018678855807795200000000000000000000547 : ℕ).Prime := cert_prime cert_26_data cert_26_ok
  rw [x_26_val, prime_26_val] at hno
  exact False.elim (hno ⟨40478622579503143982640460496848031649430094584524928694772860444085831207405755545018678855807795200000000000000000000547, hp, by omega, by omega⟩)

private def cert_27_data : PrimCert :=
  PrimCert.pock 4128819503109320686229326970678499228241869647621542726866831765296754783155387065591905243292395110400000000000000000000353 3 [
    (PrimCert.small 2, 5, 2064409751554660343114663485339249614120934823810771363433415882648377391577693532795952621646197555200000000000000000000176),
    (PrimCert.small 11, 1, 3468308147681500768834179186585943956072623440163694530683419801177180664340760255433264835689629403285915773512631487996483),
    (PrimCert.small 449, 1, 3839619853175520556922332073468629043570313871631131636206760456353403516868641627308147990663756780991163492705198162102752),
    (PrimCert.pock 907 2 [
      (PrimCert.small 151, 1, 72)
    ], 1, 263981298743430412462908360549183666638778467467107073413114725145972995328221729192256234382205097479050929268508344362036),
    (PrimCert.pock 721470109725143 5 [
      (PrimCert.small 2, 1, 360735054862571),
      (PrimCert.small 17, 1, 32300515745797),
      (PrimCert.small 293, 1, 422400808206181),
      (PrimCert.pock 72422215391 7 [
        (PrimCert.small 2, 1, 36211107695),
        (PrimCert.small 5, 1, 36198778320),
        (PrimCert.small 7, 1, 1873089920),
        (PrimCert.pock 1034603077 5 [
          (PrimCert.small 2, 2, 517301538),
          (PrimCert.small 3, 1, 84164805),
          (PrimCert.small 13, 1, 368594845),
          (PrimCert.small 151, 1, 127875192),
          (PrimCert.small 167, 1, 788741301)
        ], 1, 5703322719)
      ], 1, 171372436492301)
    ], 1, 2882938224128967834119268269096169601156392421529024080143504136394938932791177205434847008977215600891166370971192320019680),
    (PrimCert.pock 39921905552931735216632163241781865732378756033160429109539167666109387055570472068241024124722401749 2 [
      (PrimCert.small 2, 2, 19960952776465867608316081620890932866189378016580214554769583833054693527785236034120512062361200874),
      (PrimCert.small 3, 1, 9939827791431671857029141759420140132525375047539198636094242603964525745037711212485056995984840879),
      (PrimCert.small 7, 1, 17412800759718227203497088079388193707309056130076434875177620991393495366402102526584861554578658110),
      (PrimCert.small 23, 1, 8315966481168077557047140462637828269031016099295561446349712498723420240771779107732685292773349346),
      (PrimCert.pock 1806887856091 2 [
        (PrimCert.small 2, 1, 903443928045),
        (PrimCert.small 3, 1, 263152182776),
        (PrimCert.small 5, 1, 296603806395),
        (PrimCert.small 47, 1, 665187046614),
        (PrimCert.pock 1281480749 2 [
          (PrimCert.small 2, 2, 640740374),
          (PrimCert.small 41, 1, 802220191),
          (PrimCert.pock 7813907 2 [
            (PrimCert.small 2, 1, 3906953),
            (PrimCert.pock 3906953 3 [
              (PrimCert.small 2, 3, 1953476),
              (PrimCert.small 7, 1, 2388052),
              (PrimCert.pock 69767 2 [
                (PrimCert.pock 34883 2 [
                  (PrimCert.small 107, 1, 28555),
                  (PrimCert.small 163, 1, 27273)
                ], 1, 23256)
              ], 1, 167117)
            ], 1, 2604636)
          ], 1, 601090553)
        ], 1, 972401099540)
      ], 1, 7668933565474675503134880577607919523768827333077841705264993232567890735866754643886859914451767966),
      (PrimCert.pock 54057171267592518763 2 [
        (PrimCert.small 2, 1, 27028585633796259381),
        (PrimCert.small 3, 2, 13733127028822949996),
        (PrimCert.small 11, 1, 8312564014701927678),
        (PrimCert.pock 273016016502992519 7 [
          (PrimCert.small 2, 1, 136508008251496259),
          (PrimCert.small 7, 2, 210691159031934287),
          (PrimCert.pock 73459 2 [
            (PrimCert.small 11, 1, 2544),
            (PrimCert.small 53, 1, 68239)
          ], 1, 58243645558314076),
          (PrimCert.pock 37924253249 3 [
            (PrimCert.small 2, 6, 18962126624),
            (PrimCert.small 7, 3, 30856387982),
            (PrimCert.small 23, 1, 2762667865)
          ], 1, 14149842747102145)
        ], 1, 53402413755147441506)
      ], 1, 17102787734258967044473986939417587802863409552733273494558621684213663758690904322860980436164686644),
      (PrimCert.pock 24950098391643791116134870747007 3 [
        (PrimCert.small 2, 1, 12475049195821895558067435373503),
        (PrimCert.small 3, 2, 16028505144448907900298449972629),
        (PrimCert.small 47, 1, 16568152252450298249333790236091),
        (PrimCert.pock 4801 7 [
          (PrimCert.small 2, 6, 2400),
          (PrimCert.small 5, 2, 330)
        ], 1, 8786721552491501695637079194748),
        (PrimCert.pock 6142854003436978780557161 6 [
          (PrimCert.small 2, 3, 3071427001718489390278580),
          (PrimCert.small 5, 1, 4288011498451241217946466),
          (PrimCert.small 31, 1, 4559905073114362023251546),
          (PrimCert.pock 8831 2 [
            (PrimCert.pock 883 2 [
              (PrimCert.small 7, 2, 439)
            ], 1, 6224)
          ], 1, 4336188513038924613200808),
          (PrimCert.pock 13711 2 [
            (PrimCert.small 457, 1, 5099)
          ], 1, 378458831057005813235155),
          (PrimCert.pock 40913769380999 7 [
            (PrimCert.small 2, 1, 20456884690499),
            (PrimCert.small 59, 1, 34149628488210),
            (PrimCert.pock 2141 2 [
              (PrimCert.small 107, 1, 1771)
            ], 1, 22391699283215),
            (PrimCert.pock 161946221 7 [
              (PrimCert.small 2, 2, 80973110),
              (PrimCert.small 5, 1, 12137034),
              (PrimCert.small 23, 1, 99346289),
              (PrimCert.pock 352057 11 [
                (PrimCert.small 2, 3, 176028),
                (PrimCert.small 3, 1, 324035),
                (PrimCert.pock 14669 2 [
                  (PrimCert.small 193, 1, 5074)
                ], 1, 137703)
              ], 1, 8961920)
            ], 1, 12197215119469)
          ], 1, 184968635958348096772939)
        ], 1, 21747411587598934380448892266166)
      ], 1, 18252372626764712732873647402122226283915150288299324944520223992098121824283881392828240242085082283)
    ], 1, 191097208524675377737582496079148349492384544663574175476077692941473500550879382197181305679454477848370687041982605155707)
  ]

private lemma cert_27_ok : checkCert 480 cert_27_data = true := by decide +kernel

private lemma prime_27_val : prime 27 = 103 :=
  nthPrime_eq 27 103 (by decide) (by decide)

private lemma x_27_val : x 27 = 4128819503109320686229326970678499228241869647621542726866831765296754783155387065591905243292395110400000000000000000000000 := by
  unfold x
  rw [prime_27_val, primorial_p27]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_27 : (¬ ∃ p : ℕ, p.Prime ∧ x 27 + 1 < p ∧ p < x 27 + (prime 27 / 2 + 1) ^ 2) →
    (a 27).Prime := by
  intro hno
  have hp : (4128819503109320686229326970678499228241869647621542726866831765296754783155387065591905243292395110400000000000000000000353 : ℕ).Prime := cert_prime cert_27_data cert_27_ok
  rw [x_27_val, prime_27_val] at hno
  exact False.elim (hno ⟨4128819503109320686229326970678499228241869647621542726866831765296754783155387065591905243292395110400000000000000000000353, hp, by omega, by omega⟩)

private def cert_28_data : PrimCert :=
  PrimCert.morr 4779191151239100880724170555099776426674528954514888137202895104966299596598023636163942157215813188190208000000000000000000000269 2 2389595575619550440362085277549888213337264477257444068601447552483149798299011818081971078607906594095104000000000000000000000135 3 2 [
    (PrimCert.small 2, 1, (0, 2389595575619550440362085277549888213337264477257444068601447552483149798299011818081971078607906594095104000000000000000000000134)),
    (PrimCert.small 3, 3, (0, 1593063717079700293574723518366592142224842984838296045734298368322099865532674545387980719071937729396736000000000000000000000089)),
    (PrimCert.small 5, 1, (0, 2357753039104022864008923900947673438999193326404982764432038076044994477592112628230247870755022711014150803147721265661732508353)),
    (PrimCert.pock 76039 2 [
      (PrimCert.small 23, 1, 41354),
      (PrimCert.small 29, 1, 7191)
    ], 1, (0, 3292775361178985578494282321491977277623030880367918309142844113644354205229977903467178146217857381503644552189307291309733515534)),
    (PrimCert.pock 232784596950936039192566901833502419405369902993974736024978171774732537182333998984144206565335292765954312918370836018359 15 [
      (PrimCert.small 2, 1, 116392298475468019596283450916751209702684951496987368012489085887366268591166999492072103282667646382977156459185418009179),
      (PrimCert.small 3, 1, 101664782676629409399439055251831143532909508967315882988353383157989698509422069228507475887573600530119154485731620830564),
      (PrimCert.small 19, 1, 123997735760809928276864328571249227250987410528339639388244523330897502428474317570454436559637488773230938082395458264125),
      (PrimCert.small 23, 1, 103009310044972419820460428972234019834026232805305458461770783556606414658571896222198657929553179311897329549736793573726),
      (PrimCert.small 29, 1, 57717462662341537436063876639208643657703966444989135200372184635596666902330159785140876983362724263621507066161803291081),
      (PrimCert.pock 1861 2 [
        (PrimCert.small 5, 1, 1802),
        (PrimCert.small 31, 1, 449)
      ], 1, 120539667422252615100024093453999903664828657750479586435314475951856238111389416578830791878017655272293285823639858943847),
      (PrimCert.pock 2143 3 [
        (PrimCert.small 3, 2, 116),
        (PrimCert.small 17, 1, 560)
      ], 1, 138855995260070640759773220059062381840655748901159477882695034536693319416930772345540695121609956875027254514965545057758),
      (PrimCert.pock 3853 2 [
        (PrimCert.small 107, 1, 1765)
      ], 1, 33366108801548678029962827179042556644600183960238557264333331686373377733472754376148661629010409757880082901746688347819),
      (PrimCert.pock 2142685509463 3 [
        (PrimCert.small 2, 1, 1071342754731),
        (PrimCert.small 3, 2, 905471765663),
        (PrimCert.small 17, 1, 1361328681394),
        (PrimCert.small 31, 1, 223769254709),
        (PrimCert.small 41, 1, 1970029725301),
        (PrimCert.small 73, 1, 304677958163)
      ], 1, 12848880725777242847058723499244958664663619653180386933107849814367235669404384870545185494038823636944454994528336582176),
      (PrimCert.pock 209803447482863492563 2 [
        (PrimCert.small 2, 1, 104901723741431746281),
        (PrimCert.small 3, 1, 74519247257796497940),
        (PrimCert.small 23, 1, 162034656258225911750),
        (PrimCert.pock 1049 2 [
          (PrimCert.small 131, 1, 868)
        ], 1, 138286730153253347918),
        (PrimCert.pock 44453 2 [
          (PrimCert.pock 11113 2 [
            (PrimCert.small 463, 1, 6824)
          ], 1, 38526)
        ], 1, 134357746715882411661),
        (PrimCert.pock 76243 2 [
          (PrimCert.small 97, 1, 51475),
          (PrimCert.small 131, 1, 31655)
        ], 1, 138689114693760789525)
      ], 1, 119338709115538433230629766394285122913688016076384142744571926121530267064320364762059076606681416142674862176987365022468),
      (PrimCert.pock 443184893988750461178776907857197924772682252292465568592781235630520557531 2 [
        (PrimCert.small 2, 1, 221592446994375230589388453928598962386341126146232784296390617815260278765),
        (PrimCert.small 5, 1, 189305639048699861502869475467516556237075224165149959411444711064155967375),
        (PrimCert.small 7, 1, 425589441666567718972830982909907171592887168644376243439737306899238056746),
        (PrimCert.small 331, 1, 195725740348997860092353705874523092906398397664608649777664041535576018901),
        (PrimCert.pock 38440289 3 [
          (PrimCert.small 2, 5, 19220144),
          (PrimCert.small 41, 1, 2516334),
          (PrimCert.small 83, 1, 11407069)
        ], 1, 236248952747942508100597182558621388810861137086884646790901077597067093309),
        (PrimCert.pock 287310437039897 3 [
          (PrimCert.small 2, 3, 143655218519948),
          (PrimCert.small 431, 1, 182208428771729),
          (PrimCert.pock 83326692877 2 [
            (PrimCert.small 2, 2, 41663346438),
            (PrimCert.small 3, 1, 12755027926),
            (PrimCert.small 7, 1, 77113785260),
            (PrimCert.pock 4373 2 [
              (PrimCert.pock 1093 2 [
                (PrimCert.small 7, 1, 410),
                (PrimCert.small 13, 1, 538)
              ], 1, 3790)
            ], 1, 69627815213)
          ], 1, 115077897814106)
        ], 1, 26786104086298848159720107887792648886294230349572651982649833888622968068),
        (PrimCert.pock 1731892248116487169780383540639097551249221301973 2 [
          (PrimCert.small 2, 2, 865946124058243584890191770319548775624610650986),
          (PrimCert.small 3, 1, 827968727982431964029970969931743186540781302575),
          (PrimCert.small 7, 1, 398399840370524376589481772916512043702190967509),
          (PrimCert.pock 34301261653 11 [
            (PrimCert.small 2, 2, 17150630826),
            (PrimCert.small 3, 1, 29869423362),
            (PrimCert.small 7, 2, 21775964029),
            (PrimCert.small 101, 1, 13891545603),
            (PrimCert.small 131, 1, 2618208739)
          ], 1, 902679767916939041364607860997059463910142600015),
          (PrimCert.pock 601078906866575050409332679935996061 2 [
            (PrimCert.small 2, 2, 300539453433287525204666339967998030),
            (PrimCert.small 5, 1, 423024979021573093182631557979727480),
            (PrimCert.pock 30053945343328752520466633996799803 2 [
              (PrimCert.small 2, 1, 15026972671664376260233316998399901),
              (PrimCert.small 17, 1, 361273713608398853601825522426446),
              (PrimCert.small 113, 1, 3225657227705290809755405585643803),
              (PrimCert.small 127, 1, 10807127346014023388968900811153110),
              (PrimCert.pock 208529 3 [
                (PrimCert.small 2, 4, 104264),
                (PrimCert.pock 13033 2 [
                  (PrimCert.small 181, 1, 12277)
                ], 1, 12029)
              ], 1, 29234728162071033701847422984313148),
              (PrimCert.pock 295375146607249869206707 5 [
                (PrimCert.small 2, 1, 147687573303624934603353),
                (PrimCert.small 3, 1, 292880124624196533803070),
                (PrimCert.small 11, 1, 222761947658534974667304),
                (PrimCert.small 17, 1, 76726918017262305306770),
                (PrimCert.pock 97583 2 [
                  (PrimCert.small 503, 1, 34694)
                ], 1, 65756936378405316016120),
                (PrimCert.pock 39085399 3 [
                  (PrimCert.small 2, 1, 19542699),
                  (PrimCert.small 3, 2, 25309964),
                  (PrimCert.small 11, 1, 35826503),
                  (PrimCert.small 307, 1, 2613881)
                ], 1, 50831555744517138174370)
              ], 1, 8904355249789269544211618953431913)
            ], 1, 1524229371631235780977436612497736)
          ], 1, 352527322386041702413070084226017685534079647810)
        ], 1, 109017556425680763198259104375742404849138139170480776995648834842673738938)
      ], 1, 165825358656125605365858450620677650702960896988664833821414893374930520832636894436230367596693974101664758542627651339639)
    ], 1, (0, 4054598879917458392152432503106655396150093907199356895281873372012922040871899717580492219503999816017944224545185848999811288431))
  ]

private lemma cert_28_ok : checkCert 480 cert_28_data = true := by decide +kernel

private lemma prime_28_val : prime 28 = 107 :=
  nthPrime_eq 28 107 (by decide) (by decide)

private lemma x_28_val : x 28 = 4779191151239100880724170555099776426674528954514888137202895104966299596598023636163942157215813188190208000000000000000000000000 := by
  unfold x
  rw [prime_28_val, primorial_p28]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_28 : (¬ ∃ p : ℕ, p.Prime ∧ x 28 + 1 < p ∧ p < x 28 + (prime 28 / 2 + 1) ^ 2) →
    (a 28).Prime := by
  intro hno
  have hp : (4779191151239100880724170555099776426674528954514888137202895104966299596598023636163942157215813188190208000000000000000000000269 : ℕ).Prime := cert_prime cert_28_data cert_28_ok
  rw [x_28_val, prime_28_val] at hno
  exact False.elim (hno ⟨4779191151239100880724170555099776426674528954514888137202895104966299596598023636163942157215813188190208000000000000000000000269, hp, by omega, by omega⟩)

private def cert_29_data : PrimCert :=
  PrimCert.pock 516152644333822895118210419950775854080849127087607918817912671336360356432586552705705752979307824324542464000000000000000000002111 7 [
    (PrimCert.small 2, 1, 258076322166911447559105209975387927040424563543803959408956335668180178216293276352852876489653912162271232000000000000000000001055),
    (PrimCert.small 5, 1, 106771298103756533316464595969134739728883345913275074887725086117392276299991634489846884569475380615221735584870561575986907256542),
    (PrimCert.small 401, 1, 494575881504602133905078760393994528291506423013201070097289801323325663941040503064342404042521864599727654457468080542304707144880),
    (PrimCert.pock 4751 3 [
      (PrimCert.small 5, 3, 4604)
    ], 1, 279638312800860033594844279653583208676295980797912210860153935861612837608415219669555545579554847573984323327256211916399844486480),
    (PrimCert.pock 47521 17 [
      (PrimCert.small 2, 5, 23760),
      (PrimCert.small 3, 3, 23103)
    ], 1, 214396949094389769136265374741771180307109286174826635577467963995351719817825760928417501562994790167823912963627355944328503890968),
    (PrimCert.pock 132371 2 [
      (PrimCert.small 2, 1, 66185),
      (PrimCert.small 5, 1, 15866),
      (PrimCert.small 7, 1, 58528),
      (PrimCert.small 31, 1, 124135)
    ], 1, 47847264001883001725170528708528673726372896261894774408735975967315207742188500126091933307238362604435866116598630945947251153188),
    (PrimCert.pock 560531731 3 [
      (PrimCert.small 2, 1, 280265865),
      (PrimCert.small 3, 1, 13480151),
      (PrimCert.small 5, 1, 333693743),
      (PrimCert.small 11, 1, 37147548),
      (PrimCert.small 19, 1, 114739842),
      (PrimCert.pock 89399 2 [
        (PrimCert.pock 44699 2 [
          (PrimCert.pock 22349 2 [
            (PrimCert.small 151, 1, 8599)
          ], 1, 14900)
        ], 1, 29800)
      ], 1, 363547366)
    ], 1, 420563566963805405413358402105010412587126019305956181959523365398365961294591044348822851521259441731420900159956045598350905527198),
    (PrimCert.pock 838322267 2 [
      (PrimCert.small 2, 1, 419161133),
      (PrimCert.pock 419161133 2 [
        (PrimCert.small 2, 2, 209580566),
        (PrimCert.small 13, 1, 29966056),
        (PrimCert.pock 8060791 3 [
          (PrimCert.small 2, 1, 4030395),
          (PrimCert.small 3, 1, 1083546),
          (PrimCert.small 5, 1, 7399997),
          (PrimCert.pock 268693 2 [
            (PrimCert.small 2, 2, 134346),
            (PrimCert.small 3, 1, 53999),
            (PrimCert.pock 22391 2 [
              (PrimCert.pock 2239 2 [
                (PrimCert.small 373, 1, 1777)
              ], 1, 9346)
            ], 1, 155048)
          ], 1, 1606004)
        ], 1, 59269664)
      ], 1, 279440756)
    ], 1, 136015918416797182116493764883614518720992170217294912352234946048830240622385299968580222440530781648887827021438451504902869834069),
    (PrimCert.pock 19708477781 2 [
      (PrimCert.small 2, 2, 9854238890),
      (PrimCert.small 5, 1, 4260188592),
      (PrimCert.small 41, 1, 15866160347),
      (PrimCert.pock 1571 2 [
        (PrimCert.small 157, 1, 43)
      ], 1, 5208100055)
    ], 1, 144156162753270360583050574932502887800140835714225866440896322585711513927032378431618710686032739860105570263133843440704048396098),
    (PrimCert.pock 465056850837282624669848735448368003418665635501186820160717895679680012897506774680483 2 [
      (PrimCert.small 2, 1, 232528425418641312334924367724184001709332817750593410080358947839840006448753387340241),
      (PrimCert.small 11, 1, 450695491557283377633931080356410189402166072603703432389922790682099304740181310521562),
      (PrimCert.pock 10399 2 [
        (PrimCert.pock 1733 2 [
          (PrimCert.small 433, 1, 1502)
        ], 1, 7758)
      ], 1, 78789677895559491083401851074437375146979288676915233228403346790599281342327054579948),
      (PrimCert.pock 214943 5 [
        (PrimCert.small 2, 1, 107471),
        (PrimCert.small 7, 1, 14383),
        (PrimCert.small 13, 1, 68185),
        (PrimCert.pock 1181 2 [
          (PrimCert.small 59, 1, 247)
        ], 1, 66280)
      ], 1, 67871493211576379495428057317590542149716874681700902221879220256241964352116491304762),
      (PrimCert.pock 120046049 3 [
        (PrimCert.small 2, 5, 60023024),
        (PrimCert.small 61, 1, 94355685),
        (PrimCert.small 89, 1, 53382634)
      ], 1, 149858514582314368918362053116477842153805293902241326870564707349066810661405273844784),
      (PrimCert.pock 78780840573430612194807242068433300267550241749947740717071557180467 2 [
        (PrimCert.small 2, 1, 39390420286715306097403621034216650133775120874973870358535778590233),
        (PrimCert.small 3, 1, 56394290089121910909653566424051432195587403116081635766304387472498),
        (PrimCert.pock 15001549 2 [
          (PrimCert.small 2, 2, 7500774),
          (PrimCert.small 3, 1, 9180428),
          (PrimCert.small 17, 1, 7831193),
          (PrimCert.small 151, 1, 5218447)
        ], 1, 48229760947566891848093414323902596069181544077449095738336968879633),
        (PrimCert.pock 1736015472774633257 3 [
          (PrimCert.small 2, 3, 868007736387316628),
          (PrimCert.small 19, 1, 148893913064353333),
          (PrimCert.pock 11421154426148903 5 [
            (PrimCert.small 2, 1, 5710577213074451),
            (PrimCert.pock 5710577213074451 2 [
              (PrimCert.small 2, 1, 2855288606537225),
              (PrimCert.small 5, 2, 4250055254261946),
              (PrimCert.small 491, 1, 5180332761156888),
              (PrimCert.pock 232610069779 3 [
                (PrimCert.small 2, 1, 116305034889),
                (PrimCert.small 3, 1, 210872632399),
                (PrimCert.small 31, 1, 70115342569),
                (PrimCert.pock 18353 2 [
                  (PrimCert.small 31, 1, 1520),
                  (PrimCert.small 37, 1, 11724)
                ], 1, 224340041162)
              ], 1, 4387721775609176)
            ], 1, 475881434422871)
          ], 1, 591283110823990569)
        ], 1, 15716890750115160460284340073066371760154814514636185820631252144750),
        (PrimCert.pock 504173091990292600812895799268621398996327 5 [
          (PrimCert.small 2, 1, 252086545995146300406447899634310699498163),
          (PrimCert.small 151, 1, 16641337203746188671055984413855375885978),
          (PrimCert.small 359, 1, 426659591377945140715182328409414364481325),
          (PrimCert.pock 4650271098805480647243961328087784307 2 [
            (PrimCert.small 2, 1, 2325135549402740323621980664043892153),
            (PrimCert.small 3, 1, 2696851096663585785937171319848937603),
            (PrimCert.pock 14897 2 [
              (PrimCert.small 7, 2, 10923),
              (PrimCert.small 19, 1, 3864)
            ], 1, 2897484949299087203055736468433673204),
            (PrimCert.pock 559523 2 [
              (PrimCert.small 2, 1, 279761),
              (PrimCert.pock 279761 3 [
                (PrimCert.small 2, 4, 139880),
                (PrimCert.small 5, 1, 53301),
                (PrimCert.small 13, 1, 5138)
              ], 1, 186508)
            ], 1, 3080736909723361222729735650015006063),
            (PrimCert.pock 1130777 3 [
              (PrimCert.small 2, 3, 565388),
              (PrimCert.small 107, 1, 792402),
              (PrimCert.pock 1321 7 [
                (PrimCert.small 2, 3, 660),
                (PrimCert.small 11, 1, 394)
              ], 1, 436695)
            ], 1, 3020453615969563734385533648954546220),
            (PrimCert.pock 82230568703578060873 10 [
              (PrimCert.small 2, 3, 41115284351789030436),
              (PrimCert.small 3, 1, 42369275517458715771),
              (PrimCert.small 43, 1, 21985039542551500657),
              (PrimCert.pock 3181 2 [
                (PrimCert.small 5, 1, 2900),
                (PrimCert.small 53, 1, 2784)
              ], 1, 19237275450461662981),
              (PrimCert.pock 4261 2 [
                (PrimCert.small 71, 1, 2269)
              ], 1, 13038356368170021219)
            ], 1, 3669355889917051941409560493793399556)
          ], 1, 211629329984799331294899084785960690574963)
        ], 1, 61453507018217798293769434068489290941833770198692377024979941293284)
      ], 1, 97146764469565803773935703222877788468593358343149878737679373017742713561698084678286)
    ], 1, 174615927377052458670315394743106182065622148264146033832061776186621115766517385787437461860317406317818456647403100331442168642062)
  ]

private lemma cert_29_ok : checkCert 480 cert_29_data = true := by decide +kernel

private lemma prime_29_val : prime 29 = 109 :=
  nthPrime_eq 29 109 (by decide) (by decide)

private lemma x_29_val : x 29 = 516152644333822895118210419950775854080849127087607918817912671336360356432586552705705752979307824324542464000000000000000000000000 := by
  unfold x
  rw [prime_29_val, primorial_p29]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_29 : (¬ ∃ p : ℕ, p.Prime ∧ x 29 + 1 < p ∧ p < x 29 + (prime 29 / 2 + 1) ^ 2) →
    (a 29).Prime := by
  intro hno
  have hp : (516152644333822895118210419950775854080849127087607918817912671336360356432586552705705752979307824324542464000000000000000000002111 : ℕ).Prime := cert_prime cert_29_data cert_29_ok
  rw [x_29_val, prime_29_val] at hno
  exact False.elim (hno ⟨516152644333822895118210419950775854080849127087607918817912671336360356432586552705705752979307824324542464000000000000000000002111, hp, by omega, by omega⟩)

private def cert_30_data : PrimCert :=
  PrimCert.pock 705849064179389485532055113491084995972642798274845581141871936305899514628690762556106731314263035920298310369280000000000000000000002689 13 [
    (PrimCert.small 2, 7, 352924532089694742766027556745542497986321399137422790570935968152949757314345381278053365657131517960149155184640000000000000000000001344),
    (PrimCert.small 3, 1, 449278035528438065694810952384090960048150374337956847353009444601637503760558897810024958680756520316634471613765568160728552394806662743),
    (PrimCert.small 7, 1, 542912853498626692933061381573063171710680074372723713111985901459791161668803981183531575086016390143050251155074834923687795904834860940),
    (PrimCert.pock 262592657804832397891389551149957215763631993405820528698613071542373331335078408689027801828222855625110978560000000000000000000000001 89 [
      (PrimCert.small 2, 101, 131296328902416198945694775574978607881815996702910264349306535771186665667539204344513900914111427812555489280000000000000000000000000),
      (PrimCert.small 3, 52, 128976606378188634419040445564910856426245916929630293567007919526022004053116489730933476280100815863305447149595383254127160584768134),
      (PrimCert.small 5, 25, 68375343371484529095197133817702136862724943359933787962484174410590786728107605551567078784706480673464348603608004277238123082334369)
    ], 1, 370587571618201482930251695706954648758972178655362929525514830936205441599043905106866834733132343714124530866571574088704717161540196990)
  ]

private lemma cert_30_ok : checkCert 480 cert_30_data = true := by decide +kernel

private lemma prime_30_val : prime 30 = 113 :=
  nthPrime_eq 30 113 (by decide) (by decide)

private lemma x_30_val : x 30 = 705849064179389485532055113491084995972642798274845581141871936305899514628690762556106731314263035920298310369280000000000000000000000000 := by
  unfold x
  rw [prime_30_val, primorial_p30]
  exact Nat.div_eq_of_eq_mul_left (by decide) (by decide)

private lemma case_30 : (¬ ∃ p : ℕ, p.Prime ∧ x 30 + 1 < p ∧ p < x 30 + (prime 30 / 2 + 1) ^ 2) →
    (a 30).Prime := by
  intro hno
  have hp : (705849064179389485532055113491084995972642798274845581141871936305899514628690762556106731314263035920298310369280000000000000000000002689 : ℕ).Prime := cert_prime cert_30_data cert_30_ok
  rw [x_30_val, prime_30_val] at hno
  exact False.elim (hno ⟨705849064179389485532055113491084995972642798274845581141871936305899514628690762556106731314263035920298310369280000000000000000000002689, hp, by omega, by omega⟩)

theorem OMA.solution : OMA.R_oeis_a249241_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi _ hno
  have hcases : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨
      n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨
      n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_7 hno
  · exact case_8 hno
  · exact case_9 hno
  · exact case_10
  · exact case_11 hno
  · exact case_12 hno
  · exact case_13 hno
  · exact case_14 hno
  · exact case_15 hno
  · exact case_16 hno
  · exact case_17 hno
  · exact case_18 hno
  · exact case_19 hno
  · exact case_20 hno
  · exact case_21 hno
  · exact case_22 hno
  · exact case_23 hno
  · exact case_24 hno
  · exact case_25 hno
  · exact case_26 hno
  · exact case_27 hno
  · exact case_28 hno
  · exact case_29 hno
  · exact case_30 hno
