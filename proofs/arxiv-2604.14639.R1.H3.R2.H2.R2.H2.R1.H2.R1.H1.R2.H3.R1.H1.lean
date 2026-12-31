import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1

/-!
# Finite-weight exclusion by modular lifting

The difference between consecutive weighted rows equals a^l times a
binomial series Φ. For any odd prime divisor p of a, restricted to an
admissible residue class, Φ shifts the valuation of differences by
exactly v_p(l). The cross multiplication proof is due to xg7, building
on o4's row series. The verifier and witness data are adapted from
xg15. This version certifies groups of weights with a single theorem.

To check that every class is present we can exhibit all p−2 possible
residues, or use the degree bound after replacing l by gcd(l,p−1).
The packed data are just candidates. Every row, prime, valuation, bound,
residue and lift required by the proof is checked by the Lean kernel.
-/



namespace PeakSieve
open Finset Polynomial

/-- Saturating the root bound saves scanning the whole prime field for every power. -/
lemma cover_roots {p l : ℕ} [hp : Fact p.Prime] (hl : 0 < l)
    (ws : List ℕ) (hlen : ws.length + 1 = Nat.gcd l (p-1))
    (hn : (ws.map (· % p)).Nodup)
    (hw : ∀ w ∈ ws, (w+1)^l % p = w^l % p)
    (x : ℕ) (hx : (x+1)^l % p = x^l % p) :
    ∃ w ∈ ws, w%p = x%p := by
  let d := Nat.gcd l (p-1)
  let f : (ZMod p)[X] := (X+1)^d-X^d
  have hd : d ≠ 0 := by dsimp [d]; omega
  have fn : f ≠ 0 := by
    intro e
    have h := congrArg (eval (0:ZMod p)) e
    simp [f, zero_pow hd] at h
  have hm : IsMonicOfDegree ((X+1 : (ZMod p)[X])^d) d := by
    simpa using (isMonicOfDegree_X_add_one (1 : ZMod p)).pow d
  have deg : f.natDegree < d := hm.natDegree_sub_X_pow hd
  have root (y : ℕ) (hy : (y+1)^l % p = y^l % p) : (y:ZMod p) ∈ f.roots.toFinset := by
    have g : ((y:ZMod p)+1)^l = (y:ZMod p)^l := by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr (show (y+1)^l ≡ y^l [MOD p] from hy)
    have ny : (y:ZMod p) ≠ 0 := by intro e; simp [e,zero_pow hl.ne'] at g
    let z : ZMod p := (y+1)/y
    have gz : z^l = 1 := by dsimp [z]; rw [div_pow, g, div_self (pow_ne_zero _ ny)]
    have nz : z ≠ 0 := by intro e; simp [e,zero_pow hl.ne'] at gz
    have ord : orderOf z ∣ d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one gz)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
    have eq := orderOf_dvd_iff_pow_eq_one.mp ord
    dsimp [z] at eq
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ ny)] at eq
    rw [Multiset.mem_toFinset, mem_roots fn, IsRoot]
    simp [f,eq]
  let v := ws.map (fun (w : ℕ) => (w : ZMod p))
  have nd : v.Nodup := by
    have e : v.map ZMod.val = ws.map (· % p) := by simp [v,Function.comp_def,ZMod.val_natCast]
    exact List.Nodup.of_map _ (e.symm ▸ hn)
  have sub : v.toFinset ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨w,hw',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact root w (hw w hw')
  have eq : v.toFinset = f.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [List.toFinset_card_of_nodup nd, show v.length = ws.length by simp [v]]
    have e := (Multiset.toFinset_card_le f.roots).trans (card_roots' f)
    dsimp [d] at deg
    omega
  obtain ⟨w,hw',ew⟩ := List.mem_map.mp (List.mem_toFinset.mp (eq.symm ▸ root x hx : (x:ZMod p) ∈ v.toFinset))
  exact ⟨w, hw', (ZMod.natCast_eq_natCast_iff _ _ p).mp ew⟩

open Finset
-- The cross-product isometry and modular witness method are adapted from xg7,
-- building on the row series of o4. Only finite natural numbers are used.
variable {p a l x y k i : ℕ}

lemma desc_congr (h : x ≡ y [MOD k]) (i : ℕ) :
    x.descFactorial i ≡ y.descFactorial i [MOD k] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have aux (n : ℕ) : n.descFactorial (i+1) + i * n.descFactorial i =
        n * n.descFactorial i := by
      rw [Nat.descFactorial_succ, ← add_mul]
      by_cases e : i ≤ n
      · rw [Nat.sub_add_cancel e]
      · rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    apply Nat.ModEq.add_right_cancel (ih.mul_left i)
    rw [aux, aux]
    exact h.mul ih

lemma choose_congr [Fact p.Prime] (h : x ≡ y [MOD p^k]) (i : ℕ) :
    x.choose i ≡ y.choose i [MOD p^(k - padicValNat p i.factorial)] := by
  have d := desc_congr h i
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at d
  have aux (u v : ℕ) (uv : u ≤ v) (hv : i.factorial * u ≡ i.factorial * v [MOD p^k]) :
      u ≡ v [MOD p^(k - padicValNat p i.factorial)] := by
    rcases uv.eq_or_lt with e | e
    · rw [e]
    rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ uv), ← Nat.mul_sub,
        padicValNat_dvd_iff_le (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.sub_ne_zero_of_lt e)),
        padicValNat.mul (Nat.factorial_ne_zero _) (Nat.sub_ne_zero_of_lt e)] at hv
    rw [Nat.modEq_iff_dvd' uv, padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt e)]
    omega
  rcases le_total (x.choose i) (y.choose i) with e | e
  · exact aux _ _ e d
  · exact (aux _ _ e d.symm).symm

lemma val_small [hp : Fact p.Prime] (hl : 0 < l) : padicValNat p l < l := by
  have e := (padicValNat_dvd_iff_le (p := p) hl.ne').mpr le_rfl
  exact lt_of_lt_of_le (Nat.lt_pow_self hp.out.one_lt) (Nat.le_of_dvd hl e)
lemma lte_iff [Fact p.Prime] (ho : Odd p) (hl : 0 < l)
    (hx : ¬p ∣ x) (h : x ≡ y [MOD p]) (k : ℕ) :
    x^l ≡ y^l [MOD p^(k + padicValNat p l)] ↔ x ≡ y [MOD p^k] := by
  have aux (u v : ℕ) (hv : ¬ p ∣ v) (e : u ≡ v [MOD p]) (huv : u < v) :
      u^l ≡ v^l [MOD p^(k + padicValNat p l)] ↔ u ≡ v [MOD p^k] := by
    have ep := Nat.pow_lt_pow_left huv hl.ne'
    rw [Nat.modEq_iff_dvd' ep.le, Nat.modEq_iff_dvd' huv.le,
      padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt ep),
      padicValNat.pow_sub_pow ho huv ((Nat.modEq_iff_dvd' huv.le).mp e) hv hl.ne',
      padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt huv)]
    omega
  rcases lt_trichotomy x y with lt | eq | gt
  · exact aux _ _ (fun hd => hx ((h.dvd_iff dvd_rfl).mpr hd)) h lt
  · subst y; simp [Nat.ModEq]
  · rw [Nat.ModEq.comm, aux _ _ hx h.symm gt, Nat.ModEq.comm]

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 4096 in
theorem verify (M B L : ℕ) (hi : M ≤ 126) (hL : 0 < L) (lo : 1 ≤ M) (bl : B ≤ p^M)
    [hp : Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (ha' : 0 < a)
    (rows : List (ℕ × List ℕ)) :
    let digit (a l x i : ℕ) : ℕ :=
      (a^l)^i * ((x+1).choose (i+1)^l - x.choose (i+1)^l)

    let _phi (a l x : ℕ) : ℕ := ∑ i ∈ range (x+1), digit a l x i

    let row (a l x : ℕ) : ℕ := ∑ i ∈ range (x+1), (x.choose i * a^i)^l
    let _rest (a l x : ℕ) : ℕ := ∑ i ∈ range x, digit a l x (i+1)
    let bin (x i : ℕ) := x.descFactorial i / i.factorial
    let calcPhi (a l x n : ℕ) : ℕ :=
      ((List.range n).map fun i => (a^l)^i * ((bin (x+1) (i+1))^l - (bin x (i+1))^l)).sum
    let chk (a l p s w : ℕ) : Bool :=
      let n := M+s
      (B ≤ w) && (w < p^M) &&
      (calcPhi a l w (n/l+1) % p^n == 0)
    let tableOK (a l p s : ℕ) (ws : List ℕ) : Bool :=
      (p^s ∣ l) && (!(decide (p^(s+1) ∣ l))) &&
      (((ws.length+2 == p) && ((ws.zipIdx 1).all fun z => z.1 % p == z.2)) ||
       ((ws.length+1 == Nat.gcd l (p-1)) && decide (ws.map (· % p)).Nodup &&
         ws.all (fun w => (w+1)^l % p == w^l % p))) &&
      ws.all (chk a l p s)

    let excluded (a l r : ℕ) : Prop :=
      ¬ row a l r ≡ row a l (r+1) [MOD a^(l*(r+1))]
    ((List.range (7-L)).all fun j =>
      let row := (rows[j]?).getD (0,[])
      tableOK a (j+L) p row.1 row.2) = true →
    ∀ l x, L ≤ l → l ≤ 6 → 127 ≤ x → x < B → excluded a l x := by
  intro digit phi row rest bin calcPhi chk tableOK excluded tab
  have row_diff (a l x : ℕ) (hl : 0 < l) :
      row a l (x+1) = row a l x + a^l * phi a l x := by
    have eq : row a l x = ∑ i ∈ range (x+1+1), (x.choose i * a^i)^l := by
      rw [sum_range_succ]
      simp [row, zero_pow hl.ne']
    rw [eq]
    dsimp [row, phi]
    rw [sum_range_succ' _ (x+1), sum_range_succ' _ (x+1), mul_sum, add_right_comm,
      ← sum_add_distrib]
    congr 1
    swap
    · simp
    apply sum_congr rfl
    intro i _
    simp only [digit, mul_pow, pow_succ a, mul_pow, ← pow_mul, mul_comm i l]
    have h := Nat.pow_le_pow_left (Nat.choose_le_succ x (i+1)) l
    conv_lhs => rw [← Nat.sub_add_cancel h]
    ring
  have tail_congr {p a l x y k i : ℕ} [hp : Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (hl : 0 < l)
      (h : x ≡ y [MOD p^k]) (hi : 1 ≤ i) :
      digit a l x i ≡ digit a l y i [MOD p^(k + padicValNat p l + 1)] := by
    have hh := ((choose_congr (h.add_right 1) (i+1)).pow l).sub
      (Nat.pow_le_pow_left (Nat.choose_le_succ x (i+1)) l)
      (Nat.pow_le_pow_left (Nat.choose_le_succ y (i+1)) l)
      ((choose_congr h (i+1)).pow l)
    apply (hh.mul_left' ((a^l)^i)).of_dvd
    have h3 : 3 ≤ p := by have := hp.out.two_le; obtain ⟨t, ht⟩ := ho; omega
    have hf := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero i)
    change (p-1) * padicValNat p (i+1).factorial < i+1 at hf
    have hs := val_small (p:=p) hl
    have hm := Nat.mul_le_mul_right (padicValNat p (i+1).factorial) (show 2 ≤ p-1 by omega)
    have hb : padicValNat p (i+1).factorial ≤ i-1 := by omega
    have hc : l + (i-1) ≤ l*i := by nlinarith [Nat.sub_add_cancel hi]
    refine dvd_trans (pow_dvd_pow p (show k + padicValNat p l + 1 ≤
       l*i + (k - padicValNat p (i+1).factorial) by omega)) ?_
    rw [pow_add, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd ha _) _) dvd_rfl

  have digit_zero (a l x i : ℕ) (hl : 0 < l) (hx : x < i) : digit a l x i = 0 := by
    simp [digit, Nat.choose_eq_zero_of_lt (show x+1 < i+1 by omega),
      Nat.choose_eq_zero_of_lt (show x < i+1 by omega), zero_pow hl.ne']
  have split_phi (a l x : ℕ) : phi a l x = ((x+1)^l - x^l) + rest a l x := by
    dsimp [phi]
    rw [sum_range_succ', add_comm]
    simp [rest, digit]

  have rest_dvd {p a : ℕ} (ha : p ∣ a) (l x : ℕ) : p^l ∣ rest a l x := by
    apply dvd_sum
    intro i _
    exact dvd_mul_of_dvd_left (dvd_pow (pow_dvd_pow_of_dvd ha _) (Nat.succ_ne_zero i)) _

  have rest_congr {p a l x y k : ℕ} [Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (hl : 0 < l)
      (h : x ≡ y [MOD p^k]) :
      rest a l x ≡ rest a l y [MOD p^(k + padicValNat p l + 1)] := by
    have aux (z n : ℕ) (hz : z ≤ n) : rest a l z = ∑ i ∈ range n, digit a l z (i+1) := by
      apply sum_subset (range_mono hz)
      intro i _ hi
      simp only [mem_range] at hi
      exact digit_zero _ _ _ _ hl (by omega)
    rw [aux x (max x y) (le_max_left _ _), aux y (max x y) (le_max_right _ _)]
    exact Nat.ModEq.sum fun i _ => tail_congr ho ha hl h (by omega)
  have root_info {p a l x : ℕ} [hp : Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (hl : 0 < l)
      (hr : p ∣ phi a l x) :
      ¬ p ∣ x ∧ ¬ p ∣ x+1 ∧ p^(padicValNat p l+1) ∣ phi a l x := by
    have hs := val_small (p:=p) hl
    have hrst := rest_dvd ha l x
    rw [split_phi] at hr ⊢
    have hle : x^l ≤ (x+1)^l := Nat.pow_le_pow_left (by omega) _
    have hm := (Nat.modEq_iff_dvd' hle).mpr
      ((Nat.dvd_add_left ((dvd_pow dvd_rfl hl.ne').trans hrst)).mp hr)
    have hc : p ∣ x ↔ p ∣ x+1 := by
      exact ⟨fun e => hp.out.dvd_of_dvd_pow ((hm.dvd_iff dvd_rfl).mp (dvd_pow e hl.ne')),
        fun e => hp.out.dvd_of_dvd_pow ((hm.dvd_iff dvd_rfl).mpr (dvd_pow e hl.ne'))⟩
    have hx : ¬ p ∣ x := by
      intro e
      have d := Nat.dvd_sub (hc.mp e) e
      simp [hp.out.not_dvd_one] at d
    have hy := mt hc.mpr hx
    refine ⟨hx, hy, dvd_add ?_ ((pow_dvd_pow _ hs).trans hrst)⟩
    have eq (z : ℕ) (hz : ¬ p ∣ z) : z^(p-1) ≡ 1 [MOD p] := by
      simpa [Nat.totient_prime hp.out] using
        Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.mpr hz).symm
    have hh := (eq _ hx).trans (eq _ hy).symm
    have hp1 : 0 < p-1 := by have := hp.out.two_le; omega
    have hn : ¬p ∣ p-1 := Nat.not_dvd_of_pos_of_lt hp1 (by omega)
    have hd := (lte_iff ho hl (fun he => hx (hp.out.dvd_of_dvd_pow he)) hh 1).mpr
      (by simpa using hh)
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (p-1) l, pow_mul, pow_mul, add_comm 1] at hd
    have hz := lte_iff ho hp1 (fun he => hx (hp.out.dvd_of_dvd_pow he)) hm (padicValNat p l+1)
    rw [padicValNat.eq_zero_of_not_dvd hn, add_zero] at hz
    exact (Nat.modEq_iff_dvd' hle).mp (hz.mp hd)

  have step_iff {p a l x y k : ℕ} [hp : Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (hl : 0 < l)
      (hr : p ∣ phi a l x) (hk : 1 ≤ k) (h : x ≡ y [MOD p^k]) :
      phi a l x ≡ phi a l y [MOD p^(k + padicValNat p l + 1)] ↔
        x ≡ y [MOD p^(k+1)] := by
    obtain ⟨hx,hx',hpx⟩ := root_info ho ha hl hr
    have hm := h.of_dvd (dvd_pow dvd_rfl (by omega : k ≠ 0))
    have hy : ¬p ∣ y := fun e => hx ((hm.dvd_iff dvd_rfl).mpr e)
    have hy' : ¬p ∣ y+1 := fun e => hx' (((hm.add_right 1).dvd_iff dvd_rfl).mpr e)
    have hn : ¬ p ∣ (x+1)*y := fun e => (hp.out.dvd_mul.mp e).elim hx' hy
    have hxy : (x+1)*y ≡ (y+1)*x [MOD p] := by
      rw [add_mul, add_mul, one_mul, one_mul, mul_comm y x]
      exact hm.symm.add_left _
    have he := lte_iff ho hl hn hxy (k+1)
    rw [mul_pow, mul_pow, add_right_comm k, add_mul, add_mul, one_mul, one_mul,
      mul_comm y x] at he
    let q := p^(k + padicValNat p l + 1)
    have mul0 (z : ℕ) (hz : p^(padicValNat p l+1) ∣ z) : z * x^l ≡ z * y^l [MOD q] := by
      apply ((h.pow l).mul_left' z).of_dvd
      dsimp [q]
      rw [show k + padicValNat p l + 1 = (padicValNat p l+1)+k by omega, pow_add]
      exact mul_dvd_mul hz dvd_rfl
    have ht : rest a l x * y^l ≡ rest a l y * x^l [MOD q] := by
      have dv := (pow_dvd_pow _ (val_small (p:=p) hl)).trans (rest_dvd ha l x)
      exact (mul0 _ dv).symm.trans ((rest_congr ho ha hl h).mul_right _)
    have ident (u v : ℕ) :
        phi a l u * v^l + (u^l*v^l) = (u+1)^l * v^l + rest a l u * v^l := by
      rw [split_phi, add_mul, add_right_comm, ← add_mul,
        Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega : u ≤ u+1) l)]
    have cross : phi a l x * y^l ≡ phi a l y * x^l [MOD q] ↔ x ≡ y [MOD p^(k+1)] := by
      have v : x^l*y^l ≡ y^l*x^l [MOD q] := by rw [mul_comm]
      constructor
      · intro e
        have hh := e.add v
        rw [ident, ident] at hh
        exact (Nat.ModEq.add_left_cancel' _ (he.mp (ht.add_right_cancel hh))).symm
      · intro e
        apply v.add_right_cancel
        rw [ident, ident]
        exact (he.mpr (e.symm.add_left _)).add ht
    rw [← cross]
    constructor
    · intro e
      exact (mul0 _ hpx).symm.trans (e.mul_right _)
    · intro e
      exact Nat.ModEq.cancel_right_of_coprime
        (((hp.out.coprime_iff_not_dvd.mpr hx).pow_left _).pow_right _).gcd_eq_one
        ((mul0 _ hpx).trans e)

  have isometry {p a l x y k : ℕ} [Fact p.Prime] (ho : Odd p) (ha : p ∣ a) (hl : 0 < l)
      (hr : p ∣ phi a l x) (hm : x ≡ y [MOD p]) (hk : 1 ≤ k) :
      phi a l x ≡ phi a l y [MOD p^(k + padicValNat p l)] ↔ x ≡ y [MOD p^k] := by
    induction k, hk using Nat.le_induction with
    | base =>
      have ht := rest_congr ho ha hl (k:=1) (by simpa [Nat.ModEq] using hm)
      have ht' := ht.of_dvd (dvd_pow dvd_rfl (by omega : 1 + padicValNat p l + 1 ≠ 0))
      have he : phi a l x ≡ phi a l y [MOD p] := by
        rw [split_phi, split_phi]
        exact (Nat.ModEq.sub (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
          ((hm.add_right 1).pow l) (hm.pow l)).add ht'
      have hy := (he.dvd_iff dvd_rfl).mp hr
      rw [add_comm, pow_one]
      exact iff_of_true ((root_info ho ha hl hr).2.2.modEq_zero_nat.trans
        (root_info ho ha hl hy).2.2.zero_modEq_nat) hm
    | succ k hk ih =>
      rw [add_right_comm k 1]
      constructor
      · intro e
        have lo := ih.mp (e.of_dvd (pow_dvd_pow _ (by omega)))
        exact (step_iff ho ha hl hr hk lo).mp e
      · intro e
        exact (step_iff ho ha hl hr hk (e.of_dvd (pow_dvd_pow _ (by omega)))).mpr e
  have truncation {p a l x k : ℕ} (n : ℕ) (hl : 0 < l) (ha : p ∣ a) (h : k ≤ l * n) :
      calcPhi a l x n ≡ phi a l x [MOD p^k] := by
    have e : calcPhi a l x n = ∑ i ∈ range n, digit a l x i := by
      clear h
      induction n with
      | zero => simp [calcPhi]
      | succ n ih =>
        rw [sum_range_succ, ← ih]
        simp only [calcPhi,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero]
        simp only [digit, bin, ← Nat.choose_eq_descFactorial_div_factorial]
    rw [e]
    dsimp [phi]
    rcases le_total n (x+1) with he | he
    · have aux : x+1 = n + (x+1-n) := by omega
      conv_rhs => rw [aux, sum_range_add]
      rw [Nat.ModEq.comm, Nat.ModEq, Nat.add_mod]
      have hd : p^k ∣ ∑ i ∈ range (x+1-n), digit a l x (n+i) := by
        apply dvd_sum
        intro i _
        apply dvd_mul_of_dvd_left
        apply dvd_trans (pow_dvd_pow p (h.trans (Nat.mul_le_mul_left l (Nat.le_add_right n i))))
        rw [pow_mul]
        exact pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd ha l) _
      simp [Nat.mod_eq_zero_of_dvd hd]
    · have hh : ∑ i ∈ range (x+1), digit a l x i = ∑ i ∈ range n, digit a l x i := by
        apply sum_subset (range_mono he)
        intro i _ hi
        simp only [mem_range] at hi
        exact digit_zero _ _ _ _ hl (by omega)
      rw [hh]
  have necessary {a l x : ℕ} (ha : 0 < a) (hl : 0 < l)
      (h : (a : ℤ)^(l*(x+1)) ∣ (row a l (x+1) : ℤ) - (row a l x : ℤ)) :
      a^(l*x) ∣ phi a l x := by
    rw [row_diff _ _ _ hl, Nat.cast_add, add_sub_cancel_left, mul_add, mul_one,
      pow_add, mul_comm ((a:ℤ)^(l*x)), Nat.cast_mul, Nat.cast_pow] at h
    exact_mod_cast ((mul_dvd_mul_iff_left (by positivity : (a:ℤ)^l ≠ 0)).mp h)

  have checked {a l x : ℕ} (ho : Odd p) (ha : p ∣ a)
      (hl : 0 < l) (s : ℕ) (ws : List ℕ) (ht : tableOK a l p s ws = true)
      (hx : 127 ≤ x) (bound : x < B) : ¬ p^(min (l*x) (M+s)) ∣ phi a l x := by
    simp only [tableOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨⟨hs, hs'⟩, cover⟩, ok⟩ := ht
    rw [padicValNat_dvd_iff_le hl.ne'] at hs hs'
    have es : s = padicValNat p l := by omega
    have sl : s < l := es.symm ▸ val_small (p:=p) hl
    intro hd
    have hm : p ∣ phi a l x := (dvd_pow dvd_rfl (by positivity : min (l*x) (M+s) ≠ 0)).trans hd
    have he : (x+1)^l ≡ x^l [MOD p] := by
      rw [split_phi] at hm
      exact ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left (by omega : x ≤ x+1) l)).mpr
        ((Nat.dvd_add_left ((dvd_pow dvd_rfl hl.ne').trans (rest_dvd ha l x))).mp hm)).symm
    have hxm : x%p ≡ x [MOD p] := by simp [Nat.ModEq]
    have ex : ∃ w ∈ ws, w%p = x%p := by
      rcases cover with ⟨el, hc⟩ | hc
      · obtain ⟨hx0,hx1,_⟩ := root_info ho ha hl hm
        have h1 : x%p ≠ 0 := fun h => hx0 (Nat.dvd_of_mod_eq_zero h)
        have h2 : x%p+1 ≠ p := by
          intro e
          apply hx1
          exact ((hxm.add_right 1).dvd_iff dvd_rfl).mp (by rw [e])
        have h3 := Nat.mod_lt x hp.out.pos
        have h4 : x%p-1 < ws.length := by omega
        refine ⟨ws[x%p-1], List.getElem_mem h4, ?_⟩
        have hz := List.forall_mem_zipIdx.mp hc (x%p-1) h4
        change ws[x%p-1] % p = 1+(x%p-1) at hz
        omega
      · exact cover_roots hl ws hc.1.1 hc.1.2 hc.2 x he
    obtain ⟨w, hw, ew⟩ := ex
    have check := ok w hw
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at check
    obtain ⟨⟨low, up⟩, htest⟩ := check
    have hdw : p^(M+s) ∣ phi a l w := by
      have hlen : M+s ≤ l*((M+s)/l+1) := by
        have := Nat.mod_add_div (M+s) l
        have := Nat.mod_lt (M+s) hl
        rw [mul_add, mul_one]
        omega
      exact ((truncation (x:=w) _ hl ha hlen).dvd_iff dvd_rfl).mp (Nat.dvd_of_mod_eq_zero htest)
    let k := min M (l*x-s)
    have hk : 1 ≤ k := by
      have : l ≤ l*x := Nat.le_mul_of_pos_right _ (by omega : 0 < x)
      dsimp [k]; omega
    have heq : w ≡ x [MOD p^k] := by
      have hr : p ∣ phi a l w := (dvd_pow dvd_rfl (by omega : M+s ≠ 0)).trans hdw
      apply (isometry ho ha hl hr ew hk).mp
      rw [← es]
      have dx := (pow_dvd_pow p (show k+s ≤ min (l*x) (M+s) by dsimp [k]; omega)).trans hd
      have dw := (pow_dvd_pow p (show k+s ≤ M+s by dsimp [k]; omega)).trans hdw
      exact dw.modEq_zero_nat.trans dx.zero_modEq_nat
    by_cases high : M ≤ l*x-s
    · rw [show k = M from min_eq_left high] at heq
      have e := heq.eq_of_lt_of_lt up (bound.trans_le bl)
      omega
    · have hx' : 127*l ≤ l*x := by rw [mul_comm]; exact Nat.mul_le_mul_left l hx
      omega

  intro l x hl hu hx hb
  have ok := List.all_eq_true.mp tab (l-L) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hl] at ok
  intro d
  have d := Nat.modEq_iff_dvd.mp d
  rw [Nat.cast_pow] at d
  exact checked ho ha (by omega : 0 < l) _ _ ok hx hb
    ((pow_dvd_pow p (min_le_left _ _)).trans
      ((pow_dvd_pow_of_dvd ha _).trans (necessary ha' (by omega) d)))

/-- Read a list of base-P digits of a packed natural number. -/
def unpack (P n z : ℕ) := (List.range n).map fun i => z / P^i % P

/-- The low four bits store the valuation, the next eight the number of witnesses. -/
def unpackRow (P z : ℕ) := (z%16, unpack P (z/16%256) (z/4096))


def limit (a : ℕ) := 128*(a+1)^4*6^4
def start (a : ℕ) := if a ≤ 1001 then 3 else 6

def ok (a : ℕ) : List ℕ → Bool
  | p::M::data =>
    let B := limit a
    let rows := data.map (unpackRow (p^M))
    let L := start a
    let bin (x i : ℕ) := x.descFactorial i / i.factorial
    let calcPhi (a l x n : ℕ) : ℕ :=
      ((List.range n).map fun i => (a^l)^i * ((bin (x+1) (i+1))^l - (bin x (i+1))^l)).sum
    let chk (a l p s w : ℕ) : Bool :=
      let n := M+s
      (B ≤ w) && (w < p^M) &&
      (calcPhi a l w (n/l+1) % p^n == 0)
    let tableOK (a l p s : ℕ) (ws : List ℕ) : Bool :=
      (p^s ∣ l) && (!(decide (p^(s+1) ∣ l))) &&
      (((ws.length+2 == p) && ((ws.zipIdx 1).all fun z => z.1 % p == z.2)) ||
       ((ws.length+1 == Nat.gcd l (p-1)) && decide (ws.map (· % p)).Nodup &&
         ws.all (fun w => (w+1)^l % p == w^l % p))) &&
      ws.all (chk a l p s)

    decide (1 ≤ M) && decide (B ≤ p^M) && decide (Nat.Prime p) &&
    decide (Odd p) && decide (p ∣ a) && decide (0 < a) &&
    decide (M ≤ 126) &&
    ((List.range (7-L)).all fun j =>
      let row := (rows[j]?).getD (0,[])
      tableOK a (j+L) p row.1 row.2)
  | _ => false

def good (a : ℕ) : Prop :=
  let D (l n : ℕ) := ∑ i ∈ range (n+1), (n.choose i*a^i)^l
  ∀ l x : ℕ, start a ≤ l → l ≤ 6 → 127 ≤ x → x < limit a →
    ¬ D l x ≡ D l (x+1) [MOD a^(l*(x+1))]

lemma sound (a : ℕ) (t : List ℕ) (h : ok a t = true) : good a := by
  match t with
  | p::M::data =>
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨lo,bl⟩,hp⟩,ho⟩,ha⟩,ha'⟩,hi⟩,tr⟩ := h
    have : Fact p.Prime := ⟨hp⟩
    exact verify M (limit a) (start a) hi (by unfold start; split <;> decide)
      lo bl ho ha ha' (data.map (unpackRow (p^M))) tr
  | [] => simp [ok] at h
  | [_] => simp [ok] at h

/-- A certificate for the half-open interval of indices [lo,hi).
Each index k represents the odd weight 2k+1. -/
structure Span (lo hi : ℕ) : Type where
  spec : ∀ k, lo ≤ k → k < hi → good (2*k+1)

def batch (lo hi : ℕ) (ts : List (List ℕ)) :=
  (List.range (hi-lo)).all fun i => ok (2*(lo+i)+1) ((ts[i]?).getD [])

def block (lo hi : ℕ) (ts : List (List ℕ)) (h : batch lo hi ts = true) : Span lo hi := by
  constructor
  intro k lower upper
  have t := List.all_eq_true.mp h (k-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lower] at t
  exact sound _ _ t

def joinBlocks {u v w : ℕ} (a : Span u v) (b : Span v w) : Span u w := by
  constructor
  intro k lo hi
  rcases lt_or_ge k v with e|e
  · exact a.spec _ lo e
  · exact b.spec _ e hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part63 : Span 63 66 :=
  block 63 66
    [[127, 8, 7675167686347120298288206831115067424, 133184861007136727056, 0, 504722147672691995039172283162435203072283754757647405179821694767981170534361653260368],
     [3, 30, 1, 787128606681014288, 0, 667999201163690001],
     [131, 8, 0, 15264515834105090064, 50271928284290385663225587648229580697709955184922658522419447250726976, 197889567550481281040]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part66 : Span 66 69 :=
  block 66 69
    [[7, 18, 9804442073001511509705964696576032, 2101285012603461648, 0, 4352358279252742553400485414269153685436569908275288126185311699119365763473488],
     [3, 32, 1, 5083094522195746832, 0, 3155877002783948817],
     [137, 7, 0, 1322846299881805238964498045971697199745146908720, 0, 1178074099308507152]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part69 : Span 69 72 :=
  block 69 72
    [[139, 7, 1575238973386945690566337708470304, 401017777235832848, 0, 1030832776687161323354711539090133545874929700165547435222104286343034462474320],
     [3, 31, 1, 1880044129411428368, 0, 1417931286189961233],
     [11, 14, 0, 896628437942362128, 61165324920110604118357067040876721156947474555213838383538240, 835287418264080400]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part72 : Span 72 75 :=
  block 72 75
    [[5, 21, 0, 283912010189172651141984335327622124331459465264, 1, 860738941407997968],
     [3, 31, 1, 1940505333934194704, 0, 1165293674432315409],
     [149, 8, 0, 58250291954699165343764032149711471636786738266688061488, 0, 379383874733195935760]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part75 : Span 75 78 :=
  block 75 78
    [[151, 7, 8272244489526799395730783138734112, 6787454985816551440, 5740715746591926778432544143790805881944912324292281766367006784, 42533561179898123634134815880965358638676036361691152575070782604562778094493776],
     [3, 30, 1, 634430168675737616, 0, 590031653929885713],
     [5, 21, 0, 114406893281059830068798086547510461996790665264, 1, 1447213118687997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part78 : Span 78 81 :=
  block 78 81
    [[157, 8, 10725002471494305053614691367061487648, 74892282973024274680598730257150024076939014132263313456, 0, 16304907670995032989384004760435473113321477558670347330469563157132306861569384897330729040],
     [3, 31, 1, 1137593870834225168, 0, 1189924338480406545],
     [7, 18, 9574712341328776907944595289100320, 985065346291122192, 0, 16276383992288253641598500716614847280920495901152269772508008672898736815960144]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part81 : Span 81 84 :=
  block 81 84
    [[163, 7, 20596890204635628199996049820500000, 6309906554341662736, 0, 939205264618033559697658904635980642544846549730423451754126155100080055005421648],
     [3, 31, 1, 954754680580059152, 0, 1872581774363299857],
     [167, 7, 0, 12809363688418754576, 0, 5819692992766644240]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part84 : Span 84 87 :=
  block 84 87
    [[13, 14, 49838396335336048329649119466995744, 187924973318811554505417238306836080598826044583984, 0, 151501126536735431147634047636484575667623326359283833085362804660416795720261712],
     [3, 31, 1, 1483781565738569744, 0, 1162320755929784337],
     [173, 7, 0, 127614803374291734259177358082997508180448210563120, 0, 3898207204512395280]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part87 : Span 87 90 :=
  block 87 90
    [[5, 25, 0, 70899348952175761442127447685003280993377401784226185264, 1, 497918205499999997968],
     [3, 34, 1, 22850061293715423248, 0, 62125431804436099089],
     [179, 7, 0, 10645587804536725520, 0, 1145241453698367504]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part90 : Span 90 93 :=
  block 90 93
    [[181, 8, 2159759196469811354876183338626679722016, 142327234461202894371814853140658508822154695379989897264, 4317802953075945345425797036835377759492395245811640871848485228014088474688, 4272886956074376340191993856738963027545026332848099034336060283451875121209989252276127699024],
     [3, 31, 1, 1329690522608656400, 0, 1623730559948419089],
     [5, 21, 0, 432460092244812883401514089966643774570793865264, 1, 913722305631997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part93 : Span 93 96 :=
  block 93 96
    [[11, 15, 0, 7562006248327233552, 802823812522051089828872727896163035705391345520627556153414479936, 11729609163521884176],
     [3, 33, 1, 19282404483134464016, 0, 15950327347652141073],
     [191, 7, 0, 29229391961839673360, 27309405360045069764716544785382292416833891421322772441749587611712, 35298683549260910608]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part96 : Span 96 99 :=
  block 96 99
    [[193, 8, 15024539996174475281581128900453157781536, 2812423164879998987477954645725300891994986097850997248048, 0, 642674262505970687536419189013737000145883001771402735705762839519239242024594102513297670224],
     [3, 32, 1, 5353761521341972496, 0, 1828967488810479633],
     [197, 7, 0, 2796944727661472033290917273003372706743097904136240, 0, 9217603747436404752]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part99 : Span 99 102 :=
  block 99 102
    [[199, 7, 287521178437925130344631538329002016, 37372600905643204624, 0, 747674950200067708329114009965149240787143936432426835145006508234795250208194125904],
     [3, 33, 1, 8554910516605898768, 0, 19758977379206791185],
     [7, 18, 6006889089456753794039916037853216, 6470806750012370960, 0, 43015791230983181294989843250490350509043888873351383130485738743590217349070928]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part102 : Span 102 105 :=
  block 102 105
    [[5, 23, 0, 5409981645955356837641559149703969718357701801865264, 1, 29395294865567997968],
     [3, 34, 1, 47527930631555239952, 0, 22922828616593883153],
     [11, 15, 0, 17033909519794126864, 1014039552420194046847457441362892796564729133524790731897069785152, 7523563543385255952]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part105 : Span 105 108 :=
  block 105 108
    [[211, 7, 1101099849857262464723096714991173664, 24131381826785845264, 264666630752528776766267965798256131106291191851975413682518640521280, 5322143586077748110173802019037250014387931003103062303138473746249187061460770898000],
     [3, 33, 1, 8113208266240135184, 0, 20620734972339195921],
     [5, 23, 0, 3512557478691322414518425599441544298902591517065264, 1, 36914166344351997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part108 : Span 108 111 :=
  block 108 111
    [[7, 18, 3632695885650606954752892007919648, 2598289474438058000, 0, 11185198277953742819407249915436293510812319513812189668170318973863743213563984],
     [3, 32, 1, 3421260680182841360, 0, 6543888802225770513],
     [13, 16, 770463505651116284124593784877408866336, 381222693704882341392432386781574363358452279877689241648, 0, 205736677553532682235574780665954588094015605100516973264269365656261106788511269290277810256]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part111 : Span 111 114 :=
  block 111 114
    [[223, 8, 24866059874353023413292180821252537913376, 24560240122001621884944, 0, 8327745655269844955397328795031700491075129199439633273146301187966832938379302441399936281239632],
     [3, 33, 1, 12777060740107878416, 0, 8091187642932736017],
     [227, 7, 0, 32300879119773540368, 0, 94991510508161781776]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part114 : Span 114 117 :=
  block 114 117
    [[229, 7, 921959828153334220631437060857188384, 42692283849514427582704321444813633522490707685687344, 0, 94313979095073331133822813354933165335824754473999283655649749492884755139807699361872],
     [3, 32, 1, 4534417281440690192, 0, 5819924187980308497],
     [233, 7, 0, 184178699977857283287997482035688839210992159720558640, 0, 137958217468228706320]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part117 : Span 117 120 :=
  block 117 120
    [[5, 23, 0, 3627210216102556333320639799270626210258213571465264, 1, 40654943213791997968],
     [3, 32, 1, 4672579581136592912, 0, 3206150226460069905],
     [239, 7, 0, 106191940943190765584, 0, 154586790737791393808]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part120 : Span 120 123 :=
  block 120 123
    [[241, 7, 3948801571271558340669078062593687584, 236343605822320453252338692070010716936071106774442032, 19720214214718354964426893884951509053295279768059412784006142247166016, 380920977047719856230376375076856634695815452346991957460229587155937342289753539280976],
     [3, 34, 1, 39224731636558520336, 0, 47085929302498926609],
     [5, 23, 0, 4995193786774196436932699872360232071843771997065264, 1, 33357120367647997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part123 : Span 123 126 :=
  block 123 126
    [[13, 16, 343166529627305071372122314625290301472, 395859161021090910557742215093494482157208022492104826928, 0, 225856601922871771620768769680461924911014203503462278637124290750594842756641604639954088016],
     [3, 32, 1, 7086032552162983952, 0, 3674831690546065425],
     [251, 7, 0, 169715980862333812752, 32550579556074304845623168943591071583023030374630170717777533756981312, 213554307681921875984]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part126 : Span 126 129 :=
  block 126 129
    [[11, 16, 0, 165694147843398606864, 16855445505267562765170626246751930296622249851477613614882174244098112, 78405675170790514704],
     [3, 34, 1, 46413331986040913936, 0, 30482765245672443921],
     [257, 7, 0, 724574051921592704638109175594002304564810858117828656, 0, 218928651444850233360]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part129 : Span 129 132 :=
  block 129 132
    [[7, 19, 114815846181671595883566573003243552, 25058764568607678480, 0, 293761361608934216480781777906796350590892622835366053632864944666349679482138157136],
     [3, 34, 1, 32971485184494592016, 0, 47472558968018145297],
     [263, 7, 0, 174068519702451576848, 0, 259575211897464516624]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part132 : Span 132 135 :=
  block 132 135
    [[5, 23, 0, 1649229774914290839821331010971052688666119875465264, 1, 21155690812191997968],
     [3, 33, 1, 9852677994180481040, 0, 6680395080585969681],
     [269, 7, 0, 1213081701633233545203053286924639291166061383790702640, 0, 95444024547269349392]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part135 : Span 135 138 :=
  block 135 138
    [[271, 7, 3972023793105549334202504056724807712, 200951328395343581200, 113376298266056375158201289728267186639921454812847546665840643901014080, 54323387587088346879230948048810914454739254798651826101668074500297990430137559027163216],
     [3, 33, 1, 6771894424410910736, 0, 10433323905427738641],
     [5, 23, 0, 624286867118515427223732328414930388515416226185264, 1, 12033389499999997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part138 : Span 138 141 :=
  block 138 141
    [[277, 7, 39721833219545213879322747839155077152, 475074946914805052745431116871473483939790857454149680, 0, 64731992643720374873753563619147697030955100543558099025973541852671254265377947655733328],
     [3, 33, 1, 8232627262883639312, 0, 14533292840680763409],
     [281, 7, 0, 227353803993467000893343747871732389366070434198503472, 1242322197941232612720749359201244568376996195021866082007145191009153088, 5041245833397051408]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part141 : Span 141 144 :=
  block 141 144
    [[283, 7, 9799968737987621328814340196181196832, 318673242390806921232, 0, 66069933238350997273623993385011312011420175789972493667260852064886306660959704227676240],
     [3, 32, 1, 4636610576850362384, 0, 6204818958192726033],
     [7, 19, 468470820424532188984538221789970464, 37027865116225433616, 0, 667878978028813688412141798874890093936386545447156555599066355075734747966796103760]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part144 : Span 144 147 :=
  block 144 147
    [[17, 14, 0, 10265552529585840762624751928128275524511579608448483376, 0, 258926644180701462544],
     [3, 34, 1, 49013354664872071184, 0, 16637436729390641169],
     [293, 7, 0, 11186922022551092053288676626029335842021258700865122352, 0, 71268622370463117328]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part147 : Span 147 150 :=
  block 147 150
    [[5, 23, 0, 4605730904661557445906606009445173021434812009865264, 1, 44453731276767997968],
     [3, 33, 1, 19713830806832115728, 0, 15925291231459053585],
     [13, 15, 2020142091386066220669054279528017952, 468037646762968429239655737245979353371592110621114416, 0, 1015469403413790777985431059907905246371788538559507356858187152632347549851824741093456]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part150 : Span 150 153 :=
  block 150 153
    [[7, 19, 272899152430974109092438236568743968, 24536284494886260752, 0, 677562177771126909267579665506484941392099167000080382096340023747133349438199828560],
     [3, 34, 1, 23066500682230583312, 0, 61249597004439887889],
     [5, 25, 0, 53528725039099446221929927718538284805352440099152265264, 1, 132977254671327997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part153 : Span 153 156 :=
  block 153 156
    [[307, 7, 82733035257389965682830835259967463456, 991073020893126922256, 0, 4154464502880134366918073634084656481358916861224686249824799295779597397822494695844626512],
     [3, 33, 1, 19131796586591150096, 0, 21177684495787675665],
     [311, 7, 0, 346683707189659439120, 8179777126623328164149132666183427458675855863595553855860311653146759232, 672665124486860886032]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part156 : Span 156 159 :=
  block 156 159
    [[313, 7, 269284033907884169528436630981763866656, 35723361968571363392941663611697516002526304954979860528, 0, 2864813480293630382354206654255049227796319155865715679372595072101251490192805789161984080],
     [3, 32, 1, 7357161597640720400, 0, 6947362903840374801],
     [317, 7, 0, 110878917018495277655157540985775206322587500355122589744, 0, 1057799379546431528976]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part159 : Span 159 162 :=
  block 159 162
    [[11, 16, 0, 37392046455993020432, 4073205353643649136523596975536843966162089791944621819715672457019456, 87370012276891979792],
     [3, 33, 1, 17093186401572806672, 0, 18041030226456199185],
     [17, 13, 0, 1286293411010616327405667273357595259592891711426608, 0, 15029782654770876432]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part162 : Span 162 165 :=
  block 162 165
    [[5, 24, 0, 272778088559895387607181236028671265063838272226185264, 1, 102655075499999997968],
     [3, 35, 1, 73718075320376922128, 0, 142575898277541277713],
     [7, 20, 5047477309604702189297729419600367648, 202890973820630249488, 0, 9661082470374674921673083856926474194459871886465625892666538565165647596218509759889488]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part165 : Span 165 168 :=
  block 165 168
    [[331, 7, 264739205487502383921979065184336314400, 619877605004374532112, 115699284147805869520085994305496436393694406915854748758822185626323320896, 38104518739079649925902176034159086228133763706197210845752289937249754877845567094180384848],
     [3, 33, 1, 13782099147515834384, 0, 16509876174367928337],
     [5, 24, 0, 698479624951748027541375006373214686025362106678665264, 1, 118974563102111997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part168 : Span 168 171 :=
  block 168 171
    [[337, 7, 44208574083212374593084982653145763872, 328815493645262335460624376865858270043521842236026662960, 0, 14224061118421266704456916166373433811260922847498049780804839381615760393565654317556400208],
     [3, 33, 1, 21074133628934053904, 0, 11982406817759309841],
     [11, 16, 0, 34818769108688388112, 2536303157088585751152056636892082665348021932075938078443701289570368, 35937082045513412624]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part171 : Span 171 174 :=
  block 171 174
    [[7, 20, 10611877836066840217598634394640363552, 75323900492248702992, 0, 594669226302140229531820886424606691998197600521063499844898595380750807899447253700688],
     [3, 36, 1, 205724486011148824592, 0, 309436114202551717905],
     [347, 7, 0, 707537018249442492432, 0, 568465254897440174096]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part174 : Span 174 177 :=
  block 174 177
    [[349, 7, 743559040719107158608951265437347008544, 611627461899019342227399820593563310343136412396736200752, 0, 310628691524658560230832101556617764098625865904243941446490909543007668596668503407439691856],
     [3, 33, 1, 17612013382516129808, 0, 14271241344676188177],
     [353, 7, 0, 211870888806194930955821887409523922624971516970421264432, 0, 511172986433966571536]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part177 : Span 177 180 :=
  block 177 180
    [[5, 24, 0, 380670710882046894636273315993118267204711153731465264, 1, 38304455250207997968],
     [3, 33, 1, 16390566190778773520, 0, 17541121775397449745],
     [359, 7, 0, 356598179935624757264, 0, 1775626700506819797008]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part180 : Span 180 183 :=
  block 180 183
    [[19, 14, 1698020691173023426096062197002367057952, 242898033836681814032, 0, 641270279834959011142013434709935275510816747298262356329861270711594247038692918858730188880],
     [3, 34, 1, 48458647679010045968, 0, 33259088192810930193],
     [5, 25, 0, 24081070214960310557287419535154343025077283595664265264, 1, 391870423459871997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part183 : Span 183 186 :=
  block 183 186
    [[367, 8, 142304847150655887395158964813368227237605408, 984668632293932883963920, 0, 4634413300711000329077492336101588068304687026721324143801107910808509220665619859937116259464048872972368],
     [3, 33, 1, 18099407950085521424, 0, 16194738717679968273],
     [7, 20, 10176645647913423247924897703843774496, 164316188257484603408, 0, 3536728723648999234214672364771488127206114770690787983618371505630124494248120856105040]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part186 : Span 186 189 :=
  block 186 189
    [[373, 7, 2588739322332843918803959259777731239968, 3441025831418838218924808764536384172245406698919937482800, 0, 1941949903662927886051671854624277483518775274951299668078948877407939302976615775012669919312],
     [3, 35, 1, 201046062519678668816, 0, 81689176181977931793],
     [13, 16, 1258289479666810984014905625055432929312, 1001497732087415546395678351791966529109641139589245939760, 0, 410548468071412412706186460015247810412800845042451937964665208580622552524144794571758854224]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part189 : Span 189 192 :=
  block 189 192
    [[379, 7, 4634104208988792741903979281054750928928, 736848680456895758352, 0, 2595226726470387061274646980687174179660607440860616121585018229091700607443560135828268687440],
     [3, 36, 1, 503643894938039566352, 0, 417828555979890221073],
     [383, 7, 0, 96712233361039777808, 0, 1738901075621738209296]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part192 : Span 192 195 :=
  block 192 195
    [[5, 24, 0, 596998163375079874026548839510726978507942820688265264, 1, 163787246442271997968],
     [3, 35, 1, 183164275322614792208, 0, 76857050064029605905],
     [389, 7, 0, 998929235345593877760373216042714752646026868366220828720, 0, 2717855320489223499792]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part195 : Span 195 198 :=
  block 195 198
    [[17, 14, 0, 8373255341044759796832451487197740315710032620401823792, 0, 231825214120236240912],
     [3, 35, 1, 75482698351201226768, 0, 204890928359463436305],
     [5, 25, 0, 18356666587034543555615513795427322691866629313923465264, 1, 738670570687007997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part198 : Span 198 201 :=
  block 198 201
    [[397, 7, 332682787678441509185385533865881120800, 12443032108601673971965958261239030277900309367594806636592, 0, 10079367627643541747495977082829985504842232781663023007326314882805620768200357117809641320528],
     [3, 35, 1, 148089029852193857552, 0, 140445407195545464849],
     [401, 7, 0, 16886936296484155523578878330204152571157483343160756183088, 11089915230477382019084542165366232018191179928567995623439113354695348916288, 1541255938283181219856]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part201 : Span 201 204 :=
  block 201 204
    [[13, 16, 1376734276481997570592023459540106223648, 932564434357987322508445608809989591724314768753468846128, 0, 304482927146756466392705222145877203226866523089398970934417758324089357753612196511464570960],
     [3, 34, 1, 19301060439416823824, 0, 46413039048969367569],
     [11, 16, 0, 187302685595194896400, 13784328095158915145802539580561799239469208978917971668597705225736256, 136397092129829474320]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part204 : Span 204 207 :=
  block 204 207
    [[409, 7, 13480237280914297520051103003997170815008, 15507927704013640681877892729142415072110742586848355164208, 0, 26764395949014302248005430844912087488898833700872990679491673690159708204489598360679461462096],
     [3, 37, 1, 701383962135525818384, 0, 1236366120998258876433],
     [7, 20, 14938147645473253419815307366455242784, 32035588306471219216, 0, 9743118902255803913958052783088471885612309429760124129473149508760208373557372086071376]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part207 : Span 207 210 :=
  block 207 210
    [[5, 25, 0, 91350156341469902577516765831197738281856014108214665264, 1, 503963247079711997968],
     [3, 34, 1, 54011943291622604816, 0, 51318726336403382289],
     [419, 7, 0, 4679590535598408880144, 0, 7369461178891294441488]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part210 : Span 210 213 :=
  block 210 213
    [[421, 7, 3535510631183830278116252322746832101408, 51887757959997286583960814221248256733404140716796966404144, 98489844774006101219438246525126238659224769626947079834058377910158184747072, 101729733883407003904461947547280965409359697398350143688289717100503905487268237645503119720528],
     [3, 38, 1, 1865223462169667264528, 0, 510510563550193672209],
     [5, 24, 0, 247067312545019789385408522367477484464843600226185264, 1, 172893145499999997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part213 : Span 213 216 :=
  block 213 216
    [[7, 20, 13496217193073578179139081265845223456, 112868393860334391312, 0, 9763171046517974273542503163699078229738371309234378071228598191019090714844916726542416],
     [3, 37, 1, 72316199063948947472, 0, 621889612052874981393],
     [431, 7, 0, 9415436903651609272336, 91563325779844705180524940643504378101053767598111108938994207443370752753728, 8703763898317233565712]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part216 : Span 216 219 :=
  block 216 219
    [[433, 7, 7837866951150999743722329298386497142816, 74299875677869897426803778787739523707778515476933119922224, 0, 737478532085731109511265534736264086936758770058205241480891899598261856196673280152725256384592],
     [3, 35, 1, 140490574605935620112, 0, 86233616456809676817],
     [19, 14, 2054375869343795257921166381055011852320, 1077509235969909026832, 0, 660652014677434145481779462521900638531268054909741896934188444615218864403314035735903014992]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part219 : Span 219 222 :=
  block 219 222
    [[439, 7, 9382070349948619021664717043622208585760, 10306838843719252836368, 0, 997550617467931736522485557763383559635632213848886588612721444876445213304570470865929399504976],
     [3, 34, 1, 59489972862166442000, 0, 66537367004706930705],
     [443, 7, 0, 12482511859637339926544, 0, 1749164896901050646544]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part222 : Span 222 225 :=
  block 222 225
    [[5, 24, 0, 192847494480989962705305635451126146245235442384265264, 1, 197329324868127997968],
     [3, 35, 1, 110956997892870750224, 0, 145455980721665806353],
     [449, 7, 0, 9872770074556693346714194085680092795612293169492258177072, 0, 2164699957519850143760]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part225 : Span 225 228 :=
  block 225 228
    [[11, 18, 0, 4775063502863632842768, 3609745270628360755454788158917681656286883501672689226180742954718380272623680, 13468181482175114436624],
     [3, 35, 1, 137480586141461536784, 0, 75805625049026547729],
     [5, 26, 0, 5471929548234053563083681913952703476454698068264297865264, 1, 3158714663559967997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part228 : Span 228 231 :=
  block 228 231
    [[457, 7, 13618980927784209138395122165620530728992, 34084458322586505994433869543197990116815306532437388419120, 0, 2953039324977212236259986570580401527563632435208250778286695556599833125068586387527101211598928],
     [3, 36, 1, 402139947128724594704, 0, 427603085483709116433],
     [461, 7, 0, 73754374145684447387272205923707974487616118909784801644592, 927055383142991747214457338199543582927596964835237105396767585524487085715520, 14055346173288825065488]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part231 : Span 231 234 :=
  block 231 234
    [[463, 7, 61041255298778176483103501096608320200736, 13208864794304262897680, 0, 3906726393507221468758384962028054984109639641479681931601559866687025770364403892465444218892368],
     [3, 36, 1, 229112234822369910800, 0, 483266742679408820241],
     [467, 7, 0, 6278026806526258237456, 0, 12257645267712993509392]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part234 : Span 234 237 :=
  block 234 237
    [[7, 20, 20236193242963375655813875569757585440, 178353267388671963152, 0, 10237211445511431126947273961055108437518156228577957001221243094964730776535920632549456],
     [3, 36, 1, 419003496288671936528, 0, 403949366025078968337],
     [11, 17, 0, 1793603776048068141072, 140569998954957891709266170662451311821737998542394624346252523742789099584, 1711314537429726646288]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part237 : Span 237 240 :=
  block 237 240
    [[5, 25, 0, 87435723962820849260688861736059188905389689840226185264, 1, 38117879499999997968],
     [3, 35, 1, 76026815596305854480, 0, 73013411996199510033],
     [479, 7, 0, 15273990666845678088208, 0, 7396294940726729068560]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part240 : Span 240 243 :=
  block 240 243
    [[13, 16, 833518232092023604151926741380605612064, 541484878999953446960573612645613680052807544792082436144, 0, 494510142484153952749023317374110064657951873603436695851411875391426048711932128205313372240],
     [3, 36, 1, 460699579602734669840, 0, 423416570450138927121],
     [5, 24, 0, 724249194861219125808358327647018479251894826819465264, 1, 207781229314591997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part243 : Span 243 246 :=
  block 243 246
    [[487, 7, 170315741781688823588160010211723634184224, 16320083020557527216144, 0, 15188727204065161302881060856877438313027004686490812758065225736584381501996990939923721948299344],
     [3, 37, 1, 565566712500602859536, 0, 618986031701435502609],
     [491, 7, 0, 20363956282469715054608, 3320094856715355976487963560975739023517535233001807320649420591330637368524864, 14491397961119524257808]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part246 : Span 246 249 :=
  block 246 249
    [[17, 14, 0, 17783137715467223270631794472230481373655200646137798704, 0, 160312687442394185744],
     [3, 36, 1, 578646469443988664336, 0, 211121319640205627409],
     [7, 21, 267656966154484921687279458756350570528, 1994460408892946288656, 0, 137512043139617509697460048870574702147443941204073290314412290261956557351722797242995712080]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part249 : Span 249 252 :=
  block 249 252
    [[499, 7, 141664476895938637889815709277776149786656, 6039762793386006581264, 0, 30014559539630454339306592594248564502254056278908900489426924247869729892114555670096806283169872],
     [3, 35, 1, 110469393951838744592, 0, 69398143115154092049],
     [503, 7, 0, 18378708552474937442320, 0, 8524540647938642640912]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part252 : Span 252 255 :=
  block 252 255
    [[5, 25, 0, 41043468243260950886167072735246658461629854189725065264, 1, 943981594610847997968],
     [3, 37, 1, 618184749624039694352, 0, 919120809244519469073],
     [509, 7, 0, 2125055385448298206969870783644094146773350527928615532257328, 0, 30807237295996111798288]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part255 : Span 255 258 :=
  block 255 258
    [[7, 22, 22950207529400578277625674694008575066144, 12270749148124145958928, 0, 2944387196532070386658516315789046074234054996441751728140620130929042029473678225850466991378512],
     [3, 36, 1, 236716459766679470096, 0, 366633687148795346961],
     [5, 26, 0, 611509416271511814575007029882688522914773779479427465264, 1, 894707229511391997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part258 : Span 258 261 :=
  block 258 261
    [[11, 17, 0, 937544031583971754000, 152430602064537354506140745626597183761043636859558477023946914639168319552, 1615179759263050076176],
     [3, 35, 1, 146682978942491299856, 0, 197535044299551490065],
     [521, 7, 0, 3244011151810640232852489025013872638640748755089455993110576, 16639692861474017546997632698560016289522805692739066219097310863344400770584640, 28221202434484990705680]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part261 : Span 261 264 :=
  block 261 264
    [[523, 7, 51037611034668582104672150735580070125600, 26201323884682194751504, 0, 17694829241776177548912724606690449501764901480052523876785476007563856227956706395483147219308624],
     [3, 34, 1, 58186606123110203408, 0, 67372032340404391953],
     [17, 15, 0, 72108715928285911773493817882387453183671615140201636352048, 0, 5068364250319342333968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part264 : Span 264 267 :=
  block 264 267
    [[23, 13, 0, 1266139347449284886544, 0, 673217262551664259088],
     [3, 39, 1, 11098300623845951082512, 0, 12940915931901085057041],
     [13, 16, 919580011670176097045762201485564657696, 399900796416092985049676518115186633366947440191176380464, 0, 294027288470223408806566744933469470038756986885851735079475122818700014706589413868322275408]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part267 : Span 267 270 :=
  block 267 270
    [[5, 25, 0, 25749517698274450096162128458723068732787717089821065264, 1, 898223234406751997968],
     [3, 35, 1, 101119911775746322448, 0, 83341611535193411601],
     [7, 21, 171123511530186476971759537682447257632, 2131711715649801633808, 0, 172357045869486698399210483720974502248180146967033176559968250001718918939884666697825054800]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part270 : Span 270 273 :=
  block 270 273
    [[541, 7, 47049596831290287859572411122560712499232, 4513748528006052724595155203104492357771515467885875744694320, 99228250807362354034317228848092969951123943752290420031968846920191593531330624, 185294611825287740576776603539963269948990912262808339811319429799585658266470885986097285625880656],
     [3, 36, 1, 457617629452608679952, 0, 101031680552510967825],
     [5, 25, 0, 76820690902640454915901596185945510798900679004713865264, 1, 1063977546382367997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part273 : Span 273 276 :=
  block 273 276
    [[547, 7, 163068186039194430361522373525943029051424, 234439766554698403856, 0, 1065990202897173817801120383813311914310193977526285545127599217863613786386692604564596493649612880],
     [3, 35, 1, 154280874886222802960, 0, 162917575138127958033],
     [19, 14, 1039106636078222607476935190315354443808, 2805083477256163319824, 0, 120170541690337644115845770768126327030258889890854507193829153291831417592172615033678020688]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part276 : Span 276 279 :=
  block 276 279
    [[7, 22, 2658298428362320221660017477971122028576, 14884424661133975777296, 0, 1078609056760401052534006175293972696142208219176754496519713852190817163425529315550840498716752],
     [3, 36, 1, 419415743055360409616, 0, 233582656480127279121],
     [557, 7, 0, 6387032443895808312889067828277399708416076201291656089931824, 0, 20365982059173123923984]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part279 : Span 279 282 :=
  block 279 282
    [[13, 16, 508764470024410512657464899687408816160, 429178543156430288213360521213978660968268981871697502256, 0, 49573414390012936477289376552667310934297594548961521018215228663507055117151945525950611536],
     [3, 39, 1, 5533864726145508917264, 0, 15789305804483862888465],
     [563, 7, 0, 69134653296379197046800, 0, 10369968704438501847056]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part282 : Span 282 285 :=
  block 282 285
    [[5, 24, 0, 545063276128591006643511486544418427741931410409865264, 1, 81142544963231997968],
     [3, 36, 1, 211422199735653818384, 0, 561611365261261127697],
     [569, 7, 0, 19373119149000904217540418748046510004272273101899278251642928, 0, 1320556999891438669840]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part285 : Span 285 288 :=
  block 285 288
    [[571, 7, 302318143045041622791632648504638255009824, 33247733101201360269328, 401594317115251188801588398355854931241211990789529193435849095098009416452030528, 680627540578802396927922795933653443701641669478678698380618545015024288145184359866575219804192848],
     [3, 36, 1, 220798576642872524816, 0, 102350716391955841041],
     [5, 25, 0, 28530294454449550844900355573892593316410560776226185264, 1, 489476885499999997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part288 : Span 288 291 :=
  block 288 291
    [[577, 7, 1644939582401980367178619487463915258777632, 25951468616701791001456114509328105168492586757557067863195696, 0, 8558222864958046880157760629987906238017732277425380501268888738020186541489223217475783155093618768],
     [3, 40, 1, 32138794274057191763984, 0, 33245449979108179726353],
     [7, 20, 22279503856389703578022405856348942368, 277700459485001510928, 0, 11147846260821924817620159646833870479920030162403910856737963338256776845013250413637712]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part291 : Span 291 294 :=
  block 291 294
    [[11, 17, 0, 134197428895761666064, 164991346678435356166230969171892028399980248892058964706353394857413402688, 1106798716844760584208],
     [3, 35, 1, 193809108752938135568, 0, 196752542100329685009],
     [587, 7, 0, 34196109427628375117840, 0, 16002650748510727614480]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part294 : Span 294 297 :=
  block 294 297
    [[19, 14, 2604599500979334931804808379980490940448, 3213587598521588854800, 0, 1075072485742913651681574219232275461243466668848151811691194771835677660956067778452801450064],
     [3, 35, 1, 124481755201088413712, 0, 171089785884731846673],
     [593, 7, 0, 9585816638558344791833587392205330889999190076987788083769392, 0, 15584617984772461719568]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part297 : Span 297 300 :=
  block 297 300
    [[5, 25, 0, 39359100138291670554335710142721176336652009612342665264, 1, 257769875195487997968],
     [3, 36, 1, 319477822401789497360, 0, 231614837402623725585],
     [599, 7, 0, 19921418241016812429328, 0, 38691377748637958160400]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part300 : Span 300 303 :=
  block 300 303
    [[601, 7, 1925604523259090463281148775096510096896032, 9127172173630442892415191914721614776203400042252602963537968, 48036801849281364357804904567161806941342069939324517446482637122535050798919744, 32517592448635407023418873464018142636797687229070181131612341675273163707065071870050569378343698512],
     [3, 36, 1, 207608378548645101584, 0, 128088316360948228113],
     [5, 24, 0, 690315227952684342957321623850631703402909838467465264, 1, 118791343304607997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part303 : Span 303 306 :=
  block 303 306
    [[607, 7, 937410791853382326076484649214123578908704, 17973909245792967897104, 0, 88650273285158453364730485700458577656114242136732363305803373229793284130044212363442985074312130640],
     [3, 38, 1, 3709201345823094734864, 0, 1838317539536906100753],
     [13, 16, 1597508642425497168302832527016568426528, 817763965532310637985892362181475469497815385663518011440, 0, 179591112121846249031934306240041384531767294934729391364218827516095420603272124721067946064]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part306 : Span 306 309 :=
  block 306 309
    [[613, 7, 2045259026307275858212233064622600850849824, 64645123699805899590244422639415208788491775266070669180629040, 0, 25581014126909947999462724093689973726112976664486952778653931021682188713060404101163215658373476432],
     [3, 38, 1, 1711489689754560864272, 0, 3775647326203856994321],
     [617, 7, 0, 11635452190201351126535964427953296299221962579325518067994672, 0, 34462023627267982426128]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part309 : Span 309 312 :=
  block 309 312
    [[619, 7, 2429248354987819663910373790079051611127840, 31756262384987159040016, 0, 70303551219652257736057375184534063128464482122348877997729102675865646049079956615684950992776790096],
     [3, 35, 1, 198414574406118178832, 0, 154485988661259304977],
     [7, 21, 321148769763861853717076356970769494048, 1552906112446744342544, 0, 88685706410282381944941837091966649076803893505242949851407412949623100649339497773160714320]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part312 : Span 312 315 :=
  block 312 315
    [[5, 25, 0, 41222932645419324533975217491388320573163539747426185264, 1, 1098632812499999997968],
     [3, 38, 1, 307207563862191222800, 0, 3766482264680988196881],
     [17, 14, 0, 12395533964628450698384640413823816909168713727385342000, 0, 362858281703976693776]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part315 : Span 315 318 :=
  block 315 318
    [[631, 7, 3522976025222692801078849303014758499045408, 8284548606285858488336, 7525260342297516158716867345029997176751507762202283716453866776076072520451235904, 402246087565619116890389286255990653327856614018573371347925236705702577188883558579726045580027969616],
     [3, 36, 1, 417024744171445977104, 0, 340091084338835390481],
     [5, 25, 0, 66494875908189589016685605215162277670897950946896265264, 1, 746531369303071997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part318 : Span 318 321 :=
  block 318 321
    [[7, 21, 1177122893494366719531997753023738204192, 880222300591225774096, 0, 13612635321686004277334968549863418236785270487595281491139459241055703013801953396376473680],
     [3, 36, 1, 460774956437513826320, 0, 467679829323786612753],
     [641, 7, 0, 288485415566588731802923968559497959897265757919170785164259376, 6551504346850464707444090760911387888185749103184499081276787106788457619558039616, 102994998589081978314768]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part321 : Span 321 324 :=
  block 321 324
    [[643, 7, 5606702082011340996451375699051866343546912, 117063813908109318078480, 0, 655285310587068816013653645073093234128229414749592642542948908950286248880681664429131640039128100944],
     [3, 38, 1, 3456748447726622715920, 0, 3763856759510366777361],
     [647, 6, 0, 125582606535072174096, 0, 150229643384095801360]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part324 : Span 324 327 :=
  block 324 327
    [[11, 17, 0, 918926817017829011472, 114743841940391503705617462098578414652644008119474026385443015072759312448, 1652070080355271524368],
     [3, 38, 1, 5129945949654183018512, 0, 1920637531197538852881],
     [653, 7, 0, 70231359100907840418584915085518130540177272614549858038513712, 0, 66848418286040322269200]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part327 : Span 327 330 :=
  block 327 330
    [[5, 25, 0, 108415598319517504257834731989015579308735369938422665264, 1, 1009523283067487997968],
     [3, 35, 1, 139807255625626316816, 0, 177864636129190076433],
     [659, 7, 0, 125223514111475462438928, 0, 36400066218840020779024]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part330 : Span 330 333 :=
  block 330 333
    [[661, 7, 51448021455638193612863145518499652939808, 255486750027959490406359664210894040767049536799626242824290352, 37575591434576087823812911012022511420089676830056966152241342137569193542215172160, 1008936053902735820315532164625298440389032158663745005655842225654185815899762135575924808377486680144],
     [3, 36, 1, 432845011330920067088, 0, 461045142915844476945],
     [5, 26, 0, 7944908967971466868292378096448488236122315398327926665264, 1, 5323425332938911997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part333 : Span 333 336 :=
  block 333 336
    [[23, 14, 0, 12611355947025950666768, 0, 39311407668284249292816],
     [3, 36, 1, 382854725544780414992, 0, 293866714091570372625],
     [11, 17, 0, 647914846234645139472, 71929776411943694957260175037790999114513709204492417672737426567094698048, 1915962295388551368720]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part336 : Span 336 339 :=
  block 336 339
    [[673, 7, 10837771386534750798199226913749501413978144, 613177164592200368736744609589015929884020865332525136190382128, 0, 383014531166073576678589795201217303286014772277755055097524894921743951673937752879168769881142997072],
     [3, 37, 1, 625714832512744370192, 0, 1546892594070005346321],
     [677, 7, 0, 962314387003728644874254820498821576941897178771176191220944944, 0, 183574200477081321590800]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part339 : Span 339 342 :=
  block 339 342
    [[7, 23, 1744769136445320140978599086729808954425376, 40304059749610647429136, 0, 36676611106875891575377835064513054340269564297978787147780100656618694010707422876902104694259163216],
     [3, 38, 1, 453956358475549696016, 0, 3713522214345626288145],
     [683, 7, 0, 276225809862183593164816, 0, 88357435925580742295568]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part342 : Span 342 345 :=
  block 342 345
    [[5, 26, 0, 4580523643679621531254450061462278366151989929019049865264, 1, 5382601346867231997968],
     [3, 36, 1, 358743625902034714640, 0, 252029027321049837585],
     [13, 17, 145211130827668332497516987275245402292256, 1354681646348173003568955127085000321862478085463225501081648, 0, 25948361748324910195871458358449912813731404163026007456758310354727951864778284364389920110964816]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part345 : Span 345 348 :=
  block 345 348
    [[691, 7, 22946815479569098174995423290365579573714976, 136001831775787491246096, 76608268152007829689430961954230432736791969819867349328047932332144773492693708864, 1156195690793161717455481340062220212944573179379201331068056517217892020200255165502058218749442367568],
     [3, 37, 1, 1385776695521193852944, 0, 347604971171813257233],
     [5, 25, 0, 61677485803626642859386427640146255557786515798928265264, 1, 845498585133727997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part348 : Span 348 351 :=
  block 348 351
    [[17, 15, 0, 85014276933911476294645897875932335064188431525014877364272, 0, 10454817574949315145744],
     [3, 38, 1, 1415952104506382884880, 0, 1943549584333637840913],
     [701, 7, 0, 996258661266355754738699863974277617421533104114775613527355440, 137325956651254710016624262595060119216842022102916923341322157560752304740548087872, 305473357123101144383504]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part351 : Span 351 354 :=
  block 351 354
    [[19, 14, 2015763342529475463698242680337336823840, 1617262598955547688976, 0, 1098166467177154012647492445432046107460104282405747070243509073135299671914570336234604646480],
     [3, 36, 1, 460787561653423857680, 0, 352198818102992539665],
     [7, 22, 24986669867219545327002768418023536394272, 15867812415498720751632, 0, 3223648868168693701531773266858575286194826890884739111259597115759777247025273966393774379343952]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part354 : Span 354 357 :=
  block 354 357
    [[709, 7, 7024991456985941379933563669569585875808288, 801373437798996689644631596120237361933193943812160389713154096, 0, 22290137076967137277863321932799527813216175332782345826040584909472180653011671230017982825092861821008],
     [3, 37, 1, 1269519284728578887696, 0, 703950555056190435345],
     [23, 13, 0, 1248426294072002224144, 0, 387264742465588830224]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part357 : Span 357 360 :=
  block 357 360
    [[5, 26, 0, 4739432558497507244929621000105066300748552070893981065264, 1, 3719993472302751997968],
     [3, 38, 1, 756555340035545153552, 0, 3854004151910642581521],
     [719, 6, 0, 201156820926887047184, 0, 282945827934231920656]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part360 : Span 360 363 :=
  block 360 363
    [[7, 22, 16189911406027156154816625032742849323040, 2486598017816084635664, 0, 2896360827949421092505243979545005774812418536693118072218960079110142063205058485808397498507344],
     [3, 39, 1, 11104373871269056086032, 0, 4564971674934442553361],
     [5, 26, 0, 11089571679977647399335323673051595686817029364768226185264, 1, 2016280334499999997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part363 : Span 363 366 :=
  block 363 366
    [[727, 7, 1078610717369623109676981148142764421423136, 297102948495607093415952, 0, 51166186231667179891202362666974213016659633384360688599424081279344035949305797533360608836219240579152],
     [3, 37, 1, 1332840384031715110928, 0, 1127110647990265397265],
     [17, 15, 0, 12687845091721266991704046651683818518844361235021257818160, 0, 3706503794785314897936]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part366 : Span 366 369 :=
  block 366 369
    [[733, 7, 13875617738061450087076305641829563977150496, 2989874218970652430332039777731399988753986308272609053308538928, 0, 63683082931463625830923534410252840981979099965990375364171366689019459988667507973781826037337804410960],
     [3, 36, 1, 585503240867319046160, 0, 277983200272400232465],
     [11, 18, 0, 5902788636324633088016, 2832731743390621894206018287816378684689121134052736897614837765026132201050176, 6244360060288152465424]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part369 : Span 369 372 :=
  block 369 372
    [[739, 7, 47254816131911252589347335547201519821639712, 125182727024919523131408, 0, 63838252674353174937081112625554813958167211092072731194501318746254276355371325562930957408709381161040],
     [3, 37, 1, 1308601933503307055120, 0, 790784687484652085265],
     [743, 6, 0, 460308504258626973712, 0, 344558394294627631120]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part372 : Span 372 375 :=
  block 372 375
    [[5, 25, 0, 47018478617447191431502611686166762988369175058845065264, 1, 501504380538847997968],
     [3, 36, 1, 304222757733119819792, 0, 441321863165145333777],
     [7, 22, 45053062859600925795094855607921198940192, 5504376587327253549072, 0, 460649536720571630414992515598914549194305375061238604483369635145652129068656206900733451800656]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part375 : Span 375 378 :=
  block 375 378
    [[751, 7, 65719418707883414452926177657485259863121952, 321207598289739693756432, 951923627531246084996875552178813753932225562320712892676813124944968995227038109760, 22845386938762669773915582798449364249723723308149652382682327555974568694796960583955365302353696034896],
     [3, 37, 1, 323048642771042701328, 0, 1241973354055857074193],
     [5, 25, 0, 40795701302131793868213518287881851335727962515101065264, 1, 234894188225247997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part378 : Span 378 381 :=
  block 378 381
    [[757, 7, 64395376395830233540877084352293590398267424, 5011173299136392839047875617163296381811146906471088049082462256, 0, 112347055288854649750125786935155088243307098593742029180884098935941403466648224926284827543031264526416],
     [3, 36, 1, 355146185678669418512, 0, 314363658361891090449],
     [761, 7, 0, 12407304538510384794143537212940661066480331424959866559860867120, 1895585704113193103885616146188687239649743606416423754957838362631296388233529929792, 114161532385169647628304]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part381 : Span 381 384 :=
  block 381 384
    [[7, 21, 143518689699489507039609954959593603104, 862736473484211613712, 0, 40561592454360174311275822200240140726446119321362622676750974070403478379383397139082137680],
     [3, 36, 1, 340383880820392665104, 0, 397699642137234030609],
     [13, 16, 1632058185623569868659906123982094585888, 984485509037096346120337090819647639618539252577343590448, 0, 222339394337845151143476808057296576869185563285090769368032582970935656255574781825259393104]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part384 : Span 384 387 :=
  block 384 387
    [[769, 7, 94922379033801749426652547364787297889660960, 5171833236936605488117417348862978584778673768654649145477345328, 0, 82106918026602388814246420272350053780202352595480630438165978651124976188005996855923914191811747549264],
     [3, 37, 1, 1400866686875896950800, 0, 306046994362263113745],
     [773, 6, 0, 35623661767707812868128142493224973352431297366809595952, 0, 436925021032994586640]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part387 : Span 387 390 :=
  block 387 390
    [[5, 25, 0, 97243153178234625872175842829942703113444455600226185264, 1, 471111229499999997968],
     [3, 36, 1, 293974575049077329936, 0, 279704957721073328145],
     [19, 14, 2519809964811484523115268072463607193632, 3271348480388451864592, 0, 623814914555710890164630026908059829256594106638587408504845837666114744592061160407186563152]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part390 : Span 390 393 :=
  block 390 393
    [[11, 17, 0, 736662930078219137040, 104903459540110762852423484925957111385764713213448969269551851221449498688, 2062090954037438087184],
     [3, 36, 1, 327205280990677688336, 0, 541177024859362730001],
     [5, 26, 0, 10728137354824733878838964194825334548238895668029789065264, 1, 1898707737627551997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part393 : Span 393 396 :=
  block 393 396
    [[787, 7, 43135265031810374428513209770611659409203232, 50861835720680810283024, 0, 770044927976616525956549537443437783610714192978297423543395130211176169143279535522237890072398570291280],
     [3, 38, 1, 2257031449705066110992, 0, 3869039313528264048657],
     [7, 21, 840019270004965512365424326989419683872, 826163311121058840592, 0, 133545721396693997773672774183086632207866137328438511016646870218322879186132807512127090768]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part396 : Span 396 399 :=
  block 396 399
    [[13, 16, 671126215722508416780978718985924546592, 489711125694192052477027197632935041703255858893592698928, 0, 323919135940767723317713738878029311167422201897393257554008494969764893204209098927894138960],
     [3, 37, 1, 1229507963336966840336, 0, 1403181121456979857425],
     [797, 7, 0, 25458765498117801632572654967585359435298795361505622266034208816, 0, 142248983470763424067600]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part399 : Span 399 402 :=
  block 399 402
    [[17, 15, 0, 23110183574111235747891398886201390017512766836475637927984, 0, 8319404939827725680656],
     [3, 37, 1, 1505006405836851306512, 0, 376223170439734878225],
     [11, 18, 0, 15912000510741387141136, 3679761905573437765380022007046598964414256626276619194766666483313275614421056, 16589531524780139282448]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part402 : Span 402 405 :=
  block 402 405
    [[5, 25, 0, 75011113437723599010891133584016799895253775875664265264, 1, 734408937540127997968],
     [3, 38, 1, 569802176315141582864, 0, 2103884846616666505233],
     [809, 6, 0, 50419157724629099945800612553295019603863006374867640368, 0, 574144332246152478736]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part405 : Span 405 408 :=
  block 405 408
    [[811, 7, 86046540831115612102940206059072439179391008, 446736392116199207845904, 9811197995030691925325290154149560768270645382699243566112956334131278157355262099520, 1670654895238569433305271618017415494241697310725670525629380973658686784863176399040203672570905798058064],
     [3, 37, 1, 840433748863796174864, 0, 1574855308437834035217],
     [5, 26, 0, 11619830562903852326118244132934446336908894207573481865264, 1, 1584890498382431997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part408 : Span 408 411 :=
  block 408 411
    [[19, 14, 2159933213761534339206185248776254963744, 913398841408218021904, 0, 306638747187507701365903942104605807304814434433567161397802840161383161254997186133872111696],
     [3, 36, 1, 401751388101420617744, 0, 496710477047844548625],
     [821, 7, 0, 9507284894414106747906968939905066612004081187228833356101259312, 5185120132365886917260940814611064580211662478794681982225356364424905881339351543872, 358117054077268123422736]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part411 : Span 411 414 :=
  block 411 414
    [[823, 7, 114303977924678114776702596347485218588078112, 315071814718419257716752, 0, 4165265102064314282077672883860491416639946721721862885632831590948573523788427651852825391934950445113424],
     [3, 37, 1, 1478530353149579886608, 0, 1275014997404128583697],
     [827, 7, 0, 444475521978296598454288, 0, 781634019720844263784464]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part414 : Span 414 417 :=
  block 414 417
    [[829, 7, 269243727336589495775722600810400571789365280, 71119293485418781916535060732949462650311996042941091593907900464, 0, 636984447489569095559169946017457233949852263546045474441601479354074679128870873220181867811363273519184],
     [3, 39, 1, 5785421084545680486416, 0, 3130810476155610456081],
     [7, 23, 805230754483753293515284605958060698431520, 89255792093318853185552, 0, 36148584196435438439888395887548330311783532668799656686716957513238953589026855074562353772589928528]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part417 : Span 417 420 :=
  block 417 420
    [[5, 27, 0, 798801076741839700196793359873061513913043315860953654665264, 1, 12480240351783711997968],
     [3, 36, 1, 592729977386439786512, 0, 596249087236684607505],
     [839, 6, 0, 1311473812509138030608, 0, 714334650754045870096]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part420 : Span 420 423 :=
  block 420 423
    [[29, 13, 0, 1986211832563347820995081194771919841854958129951456059957296, 0, 41302922532273633968144],
     [3, 37, 1, 672572837186677608464, 0, 1269777503915435499537],
     [5, 26, 0, 13337735928644358670094028494977064133731888346998326665264, 1, 5740139570421087997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part423 : Span 423 426 :=
  block 423 426
    [[7, 22, 19646085819057954352590658242415412981792, 1771464550700165197840, 0, 969416056947685415124590289603618969385531733695619624612965680836226389871461575545097361985616],
     [3, 38, 1, 915523874788389818384, 0, 3759384965364520812561],
     [23, 14, 0, 20811422264095191228432, 0, 33055480339173605486608]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part426 : Span 426 429 :=
  block 426 429
    [[853, 7, 340518597247797940794965139904870397462781984, 75511095703863440638763876131361932044925105371535862892563210288, 0, 2569393835348041908157592745192861607349147356211143424965441148033173271508753025252327934150290292285520],
     [3, 37, 1, 1276876040925408157712, 0, 1352537701053398929425],
     [857, 7, 0, 4132430375063707593408425334432843704171624273970736680319172656, 0, 729414807676479166976016]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part429 : Span 429 432 :=
  block 429 432
    [[859, 7, 272669005040597073685745760345228316379459616, 403083470976672761012240, 0, 4530485004761291804630708103008168995003367885299903130738676650152073269328486462092897390839395466793040],
     [3, 38, 1, 3782622373588953296912, 0, 4136060596591404949521],
     [863, 6, 0, 1236022507252598824976, 0, 846047461221393629200]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part432 : Span 432 435 :=
  block 432 435
    [[5, 25, 0, 69437472574192416983738304896539688501366894773648265264, 1, 651143521138271997968],
     [3, 38, 1, 3571674102533576261648, 0, 3769040228457686573073],
     [11, 17, 0, 1992037992952965926928, 165890132307483315528704683264763357625457852124058181913190263138057449536, 1403774837806147387408]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part435 : Span 435 438 :=
  block 435 438
    [[13, 16, 521899188769101073790237835332419821600, 613606455981265908057066608495732957528989159208676732976, 0, 276431108296053773431674818384202138706738035177090279669012662006155577061641468130927001680],
     [3, 38, 1, 533156484055085215760, 0, 2183371595719053279249],
     [5, 26, 0, 1272599926000092668316199321299791338652641062747426185264, 1, 4093054687499999997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part438 : Span 438 441 :=
  block 438 441
    [[877, 7, 125151794032608635583709107941415704319074336, 194518225166292986574086599578180304615259289222201244211912917040, 0, 13159224518495645197239380031560816984970527566869507449562146104184479590520373078637376850177112048218192],
     [3, 37, 1, 558724267589293981712, 0, 993588649973715951633],
     [881, 7, 0, 272624963263031335999661002065290559454117977227204493069994950704, 111431516090633504025297627016808958832773631687150372690265095664943078448984531333184, 1316703836395231767293968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part441 : Span 441 444 :=
  block 441 444
    [[883, 7, 572387744690311987728931314941243294864646176, 1185272406681730288644112, 0, 28552086836327624075584200730603466775771887634498738943381931551935155297259981013759295307641168828735568],
     [3, 37, 1, 1359203286773257277456, 0, 432947292984369614865],
     [887, 7, 0, 89852191496526418128912, 0, 1060241833062650407661584]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part444 : Span 444 447 :=
  block 444 447
    [[7, 22, 33680182127751760511924388609923417849888, 13878376965687229755408, 0, 2559143823168216660050776614427585119422098766433033340737035269138387168372646627031278046986320],
     [3, 36, 1, 582856432701976846352, 0, 543360036556500348945],
     [19, 15, 165973518910816191043914183834706239189024, 36966106927896275685392, 0, 996954649903753810104072006846895927475006277042447794107094732754959453274215027804288375285952592]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part447 : Span 447 450 :=
  block 447 450
    [[5, 26, 0, 10812502649592554724406278731198091506360324083866051465264, 1, 952477138978207997968],
     [3, 37, 1, 567537584895091093520, 0, 1670942300657198596113],
     [29, 13, 0, 1500698468988293512704790967330683339702210661797043042824240, 0, 29881401118016181645328]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part450 : Span 450 453 :=
  block 450 453
    [[17, 15, 0, 5682857584220348674314460984943815434022405108086839124016, 0, 8532520899286359736336],
     [3, 37, 1, 1348519065899729834000, 0, 820690998266671329297],
     [5, 27, 0, 357664226135399111165857682386789655694280219283334838665264, 1, 8265476106441887997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part453 : Span 453 456 :=
  block 453 456
    [[907, 7, 403505522156578916099141519941034717657878560, 201981224549597743071248, 0, 78297107278784425775229305057309209400360221787859938967309598954639754530395879799426915368790221937528912],
     [3, 37, 1, 1152209500588347805712, 0, 1435658845118440087569],
     [911, 7, 0, 2041336992726251008663568, 220754050660293282115152095565012522908291397116084809811633310600610739834034310053952, 1757198833880340558766096]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part456 : Span 456 459 :=
  block 456 459
    [[11, 18, 0, 13027719554586659155984, 1385774931227698433743524161114875269410953906876045502499698624015464289521728, 14194101619324551753744],
     [3, 37, 1, 1109081187313494532112, 0, 1085612481447783890961],
     [7, 22, 54411634910013942237315635305581871403040, 3682428519248506687504, 0, 3216338301553817842922355977761427175166632353461731296828331168953344215510549178878735673700432]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part459 : Span 459 462 :=
  block 459 462
    [[919, 6, 1273870588708350538457806739151704735776, 1956631772826510417936, 0, 64944144417100065847591012818289256766197708659974900081120198730300648548129632468323369040],
     [3, 38, 1, 2163992800233448173584, 0, 3304271672499319509009],
     [13, 17, 294776751666950383031525332991726589448224, 191945131695286133475781808172430251750090821882625029324848, 0, 180608201870482570083047689370409878947824164392358954420952619168336685683462910454595033348812880]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part462 : Span 462 465 :=
  block 462 465
    [[5, 26, 0, 7829304476568874208238759321790933611030057614352226185264, 1, 2417114150499999997968],
     [3, 38, 1, 4025660303949159387152, 0, 3693090598405734830097],
     [929, 6, 0, 391196591327019442451188073163475262957256328672769204272, 0, 1316510224259436380176]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part465 : Span 465 468 :=
  block 465 468
    [[7, 22, 56367502903743605152913407303372381192224, 9659211947021860089872, 0, 244136907073832388929011893808901235209036171266302071230390429676913106850499112154204852867152],
     [3, 37, 1, 879731339168708055056, 0, 1050511504833613926417],
     [5, 28, 0, 96665472555742605626150699745261666059517845506117985577865264, 1, 91980006941048031997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part468 : Span 468 471 :=
  block 468 471
    [[937, 6, 745167002287335263806726381944735572000, 1193958662115242324478963397324433297806043787014462296112, 0, 152650933650260490577401892336324181684211174198490979658755895345514838425540265056767934544],
     [3, 39, 1, 11592027166682831466512, 0, 4239816557537798053905],
     [941, 7, 0, 497512721517571291147617253046162327841642376457739881331553919024, 604318302824726226521900678398625545530300334924667277936163888775972992492301582151744, 1050780806192655553941520]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part471 : Span 471 474 :=
  block 471 474
    [[23, 14, 0, 43789033801828040802320, 0, 37218724056725137268752],
     [3, 41, 1, 99635933179842361876496, 0, 2534637325720587796497],
     [947, 7, 0, 1234946885483819794395152, 0, 657339662216907555643408]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part474 : Span 474 477 :=
  block 474 477
    [[13, 18, 44904881841773285898667554173926472447918112, 917009394570648159570694488295730735265241463455111202258444336, 0, 24167791484016389630436216218592550121119145308536187472429234371559130255369870338672290061238453375056],
     [3, 38, 1, 1007836768020340682768, 0, 2121282872092003090449],
     [953, 7, 0, 683608064436177802620052371794829607508764717505217499678208634928, 0, 1054008451354433693741072]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part477 : Span 477 480 :=
  block 477 480
    [[5, 26, 0, 12882911399814853699179883940739984514226870648824489865264, 1, 1778173674748767997968],
     [3, 37, 1, 697278974672413474832, 0, 1104695324121575796753],
     [7, 22, 4013178812610512576139302341670393368608, 13531740267044761149456, 0, 614402601749684850685860528818249353131326181832569771586281856070706045290327879165678110851152]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part480 : Span 480 483 :=
  block 480 483
    [[31, 12, 1586002880054220622627279012854262333472, 3163253807926098833424, 1062522584958060949138506769881006144675074487396545566258795287265156649024, 774738844756943366279935440074280293819635880908866578442033962342478155230200976015880355920],
     [3, 37, 1, 1704457462630349738000, 0, 1624334447604485337105],
     [5, 26, 0, 4930541249690672010670137534457845687108007833995613065264, 1, 5646214350681951997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part483 : Span 483 486 :=
  block 483 486
    [[967, 7, 1643404605417389591374808258262132733239681056, 2390931343823510039261200, 0, 174297736374069447765949762270020938051896122620979566914609468398931949442841855214916968767185772373725264],
     [3, 38, 1, 1810944851470739636240, 0, 3995812364889848369169],
     [971, 7, 0, 2825623708466034467139600, 1062616120116087550131616891353125776817335772143276470233492827551197026889681769893952, 2521547348388583777378320]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part486 : Span 486 489 :=
  block 486 489
    [[7, 23, 2615121609328362696603033661304731939770400, 54172656528675229610000, 0, 7979743053843566532038375522627764480363318882621830358202060454747608996285124469891047138417848400],
     [3, 38, 1, 4251048800878747107344, 0, 4263677080439255302161],
     [977, 6, 0, 2614629155493630099918164890540205370000738095900799062064, 0, 1781137037608914714640]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part489 : Span 489 492 :=
  block 489 492
    [[11, 18, 0, 6948641659189343408144, 975208901326238340119839035564519696545802443012409813437192497839276643135552, 12494412947067487358992],
     [3, 38, 1, 4160489999637592035344, 0, 1230791594758065909777],
     [983, 6, 0, 1082685655881149202448, 0, 1847783391887350923280]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part492 : Span 492 495 :=
  block 492 495
    [[5, 26, 0, 12260875128968147270568110421927709579194191604586115465264, 1, 5985998671316191997968],
     [3, 37, 1, 1435608087212047396880, 0, 1578637541629519937553],
     [23, 13, 0, 2017617967524002607120, 0, 1214441586127390593040]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part495 : Span 495 498 :=
  block 495 498
    [[991, 7, 1678247813984782807504070425510166043499290656, 2478103883449690489884688, 2742113929414077395230907438349974786921876682134913140259125374653877390423256403570752, 467314724348784470153239949955589844249285827122881867016771688989319155260355980879641788206564926318854224],
     [3, 37, 1, 1816609239045755539472, 0, 1662046562297524301841],
     [5, 26, 0, 1572405964296346185339704554579896927695111814251869065264, 1, 898809048524447997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part498 : Span 498 501 :=
  block 498 501
    [[997, 7, 3598973381611383514942209754030547910100705312, 2201676769961111130805870784547363364800391165673102065417135702064, 0, 2680874464390231437716668567172331033936271714893146672068156310279454225077475729534635767928583688456216656],
     [3, 38, 1, 2438085240752070406160, 0, 1786709304607902195729],
     [7, 22, 41002998171075848363134214504714473889824, 8943452130710170513424, 0, 1280769502588003616735176431821573761613857487561079155271596170466910487357449539724951546966096]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part501 : Span 501 504 :=
  block 501 504
    [[17, 15, 1521423198714834628624],
     [3, 37, 1459424077743760125969],
     [19, 15, 1253821448505655856135524256589682055368998527255745189412032669281462929786386087315768204157603920]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part504 : Span 504 507 :=
  block 504 507
    [[1009, 6, 4031758961669966000635611651568417220439884662764981390178394432880974503240981238809892290640],
     [3, 37, 713924772967364177937],
     [1013, 6, 2213026551086253686800]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part507 : Span 507 510 :=
  block 507 510
    [[5, 28, 61388859211709791997968],
     [3, 38, 4251089329516291145745],
     [1019, 6, 2292846898623774474256]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part510 : Span 510 513 :=
  block 510 513
    [[1021, 7, 3863266470528088700044834381072805435556149500884922784787830879940044332689082480367634086967883920649097296],
     [3, 37, 1358577865596372164625],
     [5, 26, 5139341649499999997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part513 : Span 513 516 :=
  block 513 516
    [[13, 17, 66829215643001604692085136836239442763144211315184045822935219157124916612818436899460441576112208],
     [3, 39, 5749154299276089770001],
     [1031, 6, 2459698883537735024656]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part516 : Span 516 519 :=
  block 516 519
    [[1033, 6, 5396578608748387238601535120818194064554855874018637782611683691657852255501100124322186625104],
     [3, 38, 1892849334916219174929],
     [17, 15, 5201363853529180856336]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part519 : Span 519 522 :=
  block 519 522
    [[1039, 6, 3425660481680330142701005203452087605064474949905131849076315767606531250512555597556686848080],
     [3, 38, 2446724426399368462353],
     [7, 24, 220629969465602778213286949430447280397686413918734863852681873126910799373879356298400728552178880651344]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part522 : Span 522 525 :=
  block 522 525
    [[5, 25, 1182439395393567997968],
     [3, 37, 1503657082973023043601],
     [1049, 6, 2728870217129535897616]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part525 : Span 525 528 :=
  block 525 528
    [[1051, 7, 13937318675027495884884275229183170252401236113262480770809644427715427657573429176719855655012296539878363216],
     [3, 37, 1181920547621316665361],
     [5, 26, 5202680657874527997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part528 : Span 528 531 :=
  block 528 531
    [[7, 22, 3716833470496483940812038169068607796014277456141254349692996424161231615313211258938563129335888],
     [3, 38, 3689939468205274353681],
     [1061, 6, 2921610089908593377296]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part531 : Span 531 534 :=
  block 531 534
    [[1063, 7, 7465041503096907333889380790622412575344359356296413310560278427955250921874346692078519212046045952409292880],
     [3, 39, 5822755995107481051153],
     [11, 17, 1927321236043764879376]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part534 : Span 534 537 :=
  block 534 537
    [[1069, 6, 5609688308189170950623410916750349856090238231518283631181833374938991660751459848736967802960],
     [3, 38, 3714880457446514839569],
     [29, 12, 1377226611227062497296]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part537 : Span 537 540 :=
  block 537 540
    [[5, 25, 1062099130499999997968],
     [3, 37, 1457228628488010514449],
     [13, 16, 249724905450581393253499600613764357881324595653375700543543588399733076661920674058042798160]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part540 : Span 540 543 :=
  block 540 543
    [[23, 13, 1724119592237233778704],
     [3, 37, 1764007242623509835793],
     [5, 27, 12486028674524511997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part543 : Span 543 546 :=
  block 543 546
    [[1087, 7, 739807175562127517020421853787818009763498104055212095671449101364918125754128185901895159662916145356644432],
     [3, 38, 4329750941919687368721],
     [1091, 6, 3453651055028138065936]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part546 : Span 546 549 :=
  block 546 549
    [[1093, 7, 8498670789313960145431787430567890736566694144908885667674702012526819679916102014504309632095924717578858576],
     [3, 37, 1245893670547786780689],
     [1097, 6, 3569190412756064108560]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part549 : Span 549 552 :=
  block 549 552
    [[7, 22, 947321858231631019466040202948227366545239598355150200728542839985994022240171723430278554488912],
     [3, 37, 1542171319708414738449],
     [1103, 6, 3687933038001673273360]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part552 : Span 552 555 :=
  block 552 555
    [[5, 25, 1067201029213407997968],
     [3, 37, 1124345769150762287121],
     [1109, 6, 3809949587358525112336]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part555 : Span 555 558 :=
  block 555 558
    [[11, 18, 11157141817710911062032],
     [3, 38, 2406588655551555813393],
     [5, 27, 7122380083877471997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part558 : Span 558 561 :=
  block 558 561
    [[1117, 7, 157209789405998542992464303619289803935473055159684971309973814127615988980762766757244940803275937816600121424],
     [3, 37, 1703275502620754219025],
     [19, 15, 823487274290518741342877001665106341091366765769739771136879236991813445056937286568351877996032080]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part561 : Span 561 564 :=
  block 561 564
    [[1123, 6, 23790658493902211139139560351483192126751852573134140569409117008753888948825337073668283285584],
     [3, 37, 1514941322681889034257],
     [7, 23, 45040682604095559681563998909035103870300538159522039567296836601817246789130228284074632109680304208]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part564 : Span 564 567 :=
  block 564 567
    [[1129, 7, 234632382512840246849668497584399765962246197532683660206740343243354177988682023589137495329184218981795594320],
     [3, 38, 4422061845824411066385],
     [11, 18, 6831051225825709277200]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part567 : Span 567 570 :=
  block 567 570
    [[5, 28, 122409691072824671997968],
     [3, 39, 12202819294995932606481],
     [17, 15, 11443963517695658729488]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part570 : Span 570 573 :=
  block 570 573
    [[7, 22, 1686095006156500276950077458728916684486626343962303385005048654690673475786645184164772429647952],
     [3, 37, 1250796348963976917009],
     [5, 26, 5784574160523807997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part573 : Span 573 576 :=
  block 573 576
    [[31, 13, 5431489440170132742497011177015459327867088259295528446302722979149058715123367813185692398314680400],
     [3, 38, 4530874133336757366801],
     [1151, 6, 4761917796927681331216]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part576 : Span 576 579 :=
  block 576 579
    [[1153, 7, 419986862051952813848104862037014430793978007639532807488858412036344488297808569181239621672717334646521827408],
     [3, 38, 2046150495609646784529],
     [13, 17, 76106130331202456867637784274359726268458638115596774262335565695081267884541444159591908949008464]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part579 : Span 579 582 :=
  block 579 582
    [[19, 15, 1224194578356663630060975846987865000817021144027973253943348070716201479311887806603140470750138448],
     [3, 39, 11989249542543914586129],
     [1163, 6, 5067668999141040144400]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part582 : Span 582 585 :=
  block 582 585
    [[5, 27, 6892758631457311997968],
     [3, 40, 33590391863890173841425],
     [7, 22, 1385014423620097473218457878889185980778631402257263869619860990229455564791386588731502324441168]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part585 : Span 585 588 :=
  block 585 588
    [[1171, 6, 150071481923411583470582536935833733816344693633028795434548920888494866093346684504804166451280],
     [3, 37, 1428286583762367582225],
     [5, 29, 610810097090499999997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part588 : Span 588 591 :=
  block 588 591
    [[11, 17, 2055783591650068299792],
     [3, 38, 2550681697507211149329],
     [1181, 6, 5556858499302877347856]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part591 : Span 591 594 :=
  block 591 594
    [[7, 23, 37792878550978635580479793873429673487608043396408316109745617107065257205305650915025976148840058960],
     [3, 38, 4290089782299881709585],
     [1187, 6, 5728412266350832042000]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part594 : Span 594 597 :=
  block 594 597
    [[29, 13, 27737628636030902337552],
     [3, 39, 11139911124058153652241],
     [1193, 6, 5904357076297128443920]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part597 : Span 597 600 :=
  block 597 600
    [[5, 26, 1619051478464927997968],
     [3, 41, 51109484657095817752593],
     [11, 17, 2039977805100092456976]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part600 : Span 600 603 :=
  block 600 603
    [[1201, 7, 1728048533708603982479137099778651322083178887896642089264874271749922247005378327469359640319689747046304469072],
     [3, 37, 1513825025817224925201],
     [5, 26, 3551995932243167997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part603 : Span 603 606 :=
  block 603 606
    [[17, 15, 9151703928543279779856],
     [3, 38, 4661116140655366574097],
     [7, 23, 6737902060990325933557652371512424232229350386966806135079036882882656457876574248004176570348933200]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part606 : Span 606 609 :=
  block 606 609
    [[1213, 6, 505141886973862314099564714718332463205763008238973454174043471298947888406408510757436943417424],
     [3, 40, 33835105466698670436369],
     [1217, 6, 6653856365733289918480]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part609 : Span 609 612 :=
  block 609 612
    [[23, 14, 38238198366986520850448],
     [3, 39, 6653381909360269324305],
     [1223, 6, 6853125649562225639440]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part612 : Span 612 615 :=
  block 612 615
    [[5, 27, 13660990119499999997968],
     [3, 38, 5073546321544050319377],
     [1229, 6, 7057343392531857653776]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part615 : Span 615 618 :=
  block 615 618
    [[1231, 6, 890251642422561837414131959695014495439279732254286704231161698389376468836773286485825914470480],
     [3, 38, 3139032413707790798865],
     [5, 26, 2191053572216991997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part618 : Span 618 621 :=
  block 618 621
    [[1237, 7, 6531809930556067258582192197946533008556284145222742352217298346706662430775893950891147793785408385531344662608],
     [3, 38, 2387491437111532883985],
     [17, 15, 6216358572068516655120]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part621 : Span 621 624 :=
  block 621 624
    [[11, 18, 16791883549063900319760],
     [3, 38, 5195296868631118606353],
     [29, 13, 35716904626154729488400]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part624 : Span 624 627 :=
  block 624 627
    [[1249, 7, 5778643169765869612087452502656958398012799728536967197018873342863044940699940771466843260853422242708820054096],
     [3, 40, 34112532426852631207953],
     [7, 22, 2718206385112402601551516039369778027574006216605965471950665308642411847590442240475024247484496]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part627 : Span 627 630 :=
  block 627 630
    [[5, 26, 2841276161254047997968],
     [3, 38, 2445113667915754737681],
     [1259, 6, 8156133635836081029136]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part630 : Span 630 633 :=
  block 630 633
    [[13, 17, 141605939826183098150829377647274784574221295621883166779747636231743991034274784397125848993099856],
     [3, 39, 12256189855747952558097],
     [5, 26, 3649409910208991997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part633 : Span 633 636 :=
  block 633 636
    [[7, 22, 1500993810230984324577373664831347218755849235159252035119478003403779158525616875175014752665680],
     [3, 38, 5222537658806940590097],
     [31, 13, 20421490170829425602473989459595706535036352327504952653362384985378726616857496806258147833553031248]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part636 : Span 636 639 :=
  block 636 639
    [[19, 15, 2508012362336051539524012913553831811125515989626562433502555044054589523230999032611200028358565968],
     [3, 38, 2568473852699328028689],
     [1277, 6, 8881275370360648679440]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part639 : Span 639 642 :=
  block 639 642
    [[1279, 6, 4285688953868902021435667220730545562457697960313332532277210669587143923761133178750108177530960],
     [3, 39, 11278314968933821775889],
     [1283, 6, 9134607487972562878480]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part642 : Span 642 645 :=
  block 642 645
    [[5, 26, 5763406474869151997968],
     [3, 38, 5177342229154825437201],
     [1289, 6, 9393932958218083860496]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part645 : Span 645 648 :=
  block 645 648
    [[1291, 6, 3934297231475547291016250663338678578768293763946621762827065510129868918652172581401270272409680],
     [3, 38, 2173303644393603665937],
     [5, 27, 25611436439299167997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part648 : Span 648 651 :=
  block 648 651
    [[1297, 6, 4734827278851424913533108601151730123504772473988806423939989038949991726572280031562668254101584],
     [3, 38, 2320181296085875413009],
     [1301, 6, 9931017145273052774416]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part651 : Span 651 654 :=
  block 651 654
    [[1303, 6, 5141075124793120697198272080175477872716716572526396603673225317772243508211142566925009338466384],
     [3, 38, 4282573523608212606993],
     [1307, 6, 10209006440277119483920]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part654 : Span 654 657 :=
  block 654 657
    [[7, 23, 61613812530141113153333026897483988756031863155694960912087234368347272674008828267488235269107904592],
     [3, 38, 4922426052292861493265],
     [13, 17, 131246261989749666725342178000845043505696065887926793226642643248573324354222036113527660275585104]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part657 : Span 657 660 :=
  block 657 660
    [[5, 28, 61795143839020831997968],
     [3, 38, 4770566936092226486289],
     [1319, 6, 10784467986345918627856]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part660 : Span 660 663 :=
  block 660 663
    [[1321, 6, 5794617795900399978179184495633755138836914090926742755038728845813886533821382175621294883307600],
     [3, 38, 5172067866796638453777],
     [5, 27, 12451856440499999997968]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part663 : Span 663 666 :=
  block 663 666
    [[1327, 6, 11166207026261145858362462064395353110156214630929273036456594046275622105884945948075366936674384],
     [3, 38, 3879229471922373836817],
     [11, 18, 11386710658032090071056]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part666 : Span 666 669 :=
  block 666 669
    [[31, 14, 420932990034204670153865617633701656069118437676324326298194858075440874387256398651598690961411043616530512],
     [3, 38, 3908435981391915556881],
     [7, 25, 10152808640302634703409471716219078963729151872835255726910397289754049274460979799813142779502290235842699344]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part669 : Span 669 672 :=
  block 669 672
    [[13, 17, 140396595082898588062250785239175740524305821056605600228010456763675408003856048435892992953184336],
     [3, 38, 4194878557470490292241],
     [17, 15, 2888378960116827500560]]
    (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
def part672 : Span 672 675 :=
  block 672 675
    [[5, 26, 4445698552672287997968],
     [3, 38, 2497816151148764987409],
     [19, 15, 2349530874513859804459437667054518483157521203017791434097731363098189677495735996940972977139576912]]
    (by decide +kernel)

def allChecked : Span 63 675 :=
  (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks part63 (joinBlocks part66 part69)) (joinBlocks part72 (joinBlocks part75 part78))) (joinBlocks (joinBlocks part81 (joinBlocks part84 part87)) (joinBlocks part90 (joinBlocks part93 part96)))) (joinBlocks (joinBlocks (joinBlocks part99 (joinBlocks part102 part105)) (joinBlocks part108 (joinBlocks part111 part114))) (joinBlocks (joinBlocks part117 (joinBlocks part120 part123)) (joinBlocks (joinBlocks part126 part129) (joinBlocks part132 part135))))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks part138 (joinBlocks part141 part144)) (joinBlocks part147 (joinBlocks part150 part153))) (joinBlocks (joinBlocks part156 (joinBlocks part159 part162)) (joinBlocks (joinBlocks part165 part168) (joinBlocks part171 part174)))) (joinBlocks (joinBlocks (joinBlocks part177 (joinBlocks part180 part183)) (joinBlocks part186 (joinBlocks part189 part192))) (joinBlocks (joinBlocks part195 (joinBlocks part198 part201)) (joinBlocks (joinBlocks part204 part207) (joinBlocks part210 part213)))))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks part216 (joinBlocks part219 part222)) (joinBlocks part225 (joinBlocks part228 part231))) (joinBlocks (joinBlocks part234 (joinBlocks part237 part240)) (joinBlocks part243 (joinBlocks part246 part249)))) (joinBlocks (joinBlocks (joinBlocks part252 (joinBlocks part255 part258)) (joinBlocks part261 (joinBlocks part264 part267))) (joinBlocks (joinBlocks part270 (joinBlocks part273 part276)) (joinBlocks (joinBlocks part279 part282) (joinBlocks part285 part288))))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks part291 (joinBlocks part294 part297)) (joinBlocks part300 (joinBlocks part303 part306))) (joinBlocks (joinBlocks part309 (joinBlocks part312 part315)) (joinBlocks (joinBlocks part318 part321) (joinBlocks part324 part327)))) (joinBlocks (joinBlocks (joinBlocks part330 (joinBlocks part333 part336)) (joinBlocks part339 (joinBlocks part342 part345))) (joinBlocks (joinBlocks part348 (joinBlocks part351 part354)) (joinBlocks (joinBlocks part357 part360) (joinBlocks part363 part366))))))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks part369 (joinBlocks part372 part375)) (joinBlocks part378 (joinBlocks part381 part384))) (joinBlocks (joinBlocks part387 (joinBlocks part390 part393)) (joinBlocks part396 (joinBlocks part399 part402)))) (joinBlocks (joinBlocks (joinBlocks part405 (joinBlocks part408 part411)) (joinBlocks part414 (joinBlocks part417 part420))) (joinBlocks (joinBlocks part423 (joinBlocks part426 part429)) (joinBlocks (joinBlocks part432 part435) (joinBlocks part438 part441))))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks part444 (joinBlocks part447 part450)) (joinBlocks part453 (joinBlocks part456 part459))) (joinBlocks (joinBlocks part462 (joinBlocks part465 part468)) (joinBlocks (joinBlocks part471 part474) (joinBlocks part477 part480)))) (joinBlocks (joinBlocks (joinBlocks part483 (joinBlocks part486 part489)) (joinBlocks part492 (joinBlocks part495 part498))) (joinBlocks (joinBlocks part501 (joinBlocks part504 part507)) (joinBlocks (joinBlocks part510 part513) (joinBlocks part516 part519)))))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks (joinBlocks part522 (joinBlocks part525 part528)) (joinBlocks part531 (joinBlocks part534 part537))) (joinBlocks (joinBlocks part540 (joinBlocks part543 part546)) (joinBlocks part549 (joinBlocks part552 part555)))) (joinBlocks (joinBlocks (joinBlocks part558 (joinBlocks part561 part564)) (joinBlocks part567 (joinBlocks part570 part573))) (joinBlocks (joinBlocks part576 (joinBlocks part579 part582)) (joinBlocks (joinBlocks part585 part588) (joinBlocks part591 part594))))) (joinBlocks (joinBlocks (joinBlocks (joinBlocks part597 (joinBlocks part600 part603)) (joinBlocks part606 (joinBlocks part609 part612))) (joinBlocks (joinBlocks part615 (joinBlocks part618 part621)) (joinBlocks (joinBlocks part624 part627) (joinBlocks part630 part633)))) (joinBlocks (joinBlocks (joinBlocks part636 (joinBlocks part639 part642)) (joinBlocks part645 (joinBlocks part648 part651))) (joinBlocks (joinBlocks part654 (joinBlocks part657 part660)) (joinBlocks (joinBlocks part663 part666) (joinBlocks part669 part672))))))))

end PeakSieve

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H1_R2_H3_R1.H1 := by
  intro a l r ha ho hl hu region _ hr bound _
  have upper : r < PeakSieve.limit a := by
    exact (Nat.lt_succ_self r).trans_le (bound.le.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 4)))
  have lower : PeakSieve.start a ≤ l := by
    unfold PeakSieve.start
    split <;> omega
  obtain ⟨k,hk⟩ := ho
  subst a
  exact PeakSieve.allChecked.spec k (by omega) (by omega) l r lower hu (by omega) upper

