import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped Classical

/-
Six strip counts from three estimates on first visits

For a scale k put H = 4^k. The pigeonhole argument works directly on
the two integer strides, including the carry from division. It gives a
positive visit by H. Up to that bound, the parent square gap and the
scaling lemmas identify the first visit at resolutions 320, 5 and 1.

Write W for the number of scales in the window. H1 asks for at least
41 W / 200 central first visits. H2 allows at most 3 W / 200 scales
where the first visit is too early or shares its interval with another
visit. Outside this exceptional set the earliest occupied interval is
a certificate whenever the first bin passes.

For the noncentral visits fold the two ends onto 64 residues. Each
width accepts exactly one member of each pair t, 63-t. Thus only the
differences C(63-t)-C(t) affect the signed excess of passes over misses.
A profile proportional to 63-2t has nonnegative signed excess for every
width. H3 bounds the sum of absolute errors after removing any one
such profile chosen for the whole window. It imposes no model for the
symmetric part of the counts.

The resulting lower bound for twice the successful count is
W + (41 - 3 - 2*3) W / 200 = 116 W / 100. Since 2 W ≥ n this gives
the desired 29 n / 100. All three frequency estimates remain open.
-/

private lemma carry (a b L : ℕ) (hp : 0 < L) :
    ∃ c : ℕ, c ≤ 1 ∧ (a+b)/L = a/L + b/L + c := by
  have h₁ := Nat.div_add_mod a L
  have h₂ := Nat.div_add_mod b L
  have h₃ := Nat.mod_lt a hp
  have h₄ := Nat.mod_lt b hp
  have lo : a/L + b/L ≤ (a+b)/L := by
    rw [Nat.le_div_iff_mul_le hp, mul_comm, mul_add]
    omega
  have hi : (a+b)/L < a/L + b/L + 2 := by
    rw [Nat.div_lt_iff_lt_mul hp, mul_comm, mul_add, mul_add, mul_two]
    omega
  exact ⟨(a+b)/L - (a/L + b/L), by omega, by omega⟩

private lemma near_of_cell {M x y z c : ℕ} (hm : 0 < M) (hc : c ≤ 1)
    (hadd : y = x + z + c) (hcell : (x % M)/320 = (y % M)/320) :
    min (z % M) (M-1-z%M) < 320 := by
  have hx := Nat.mod_lt x hm
  have hz := Nat.mod_lt z hm
  have h : y % M = (x % M + z % M + c) % M := by
    rw [hadd]
    simp only [Nat.add_mod, Nat.mod_mod]
  by_cases hl : x % M + z % M + c < M
  · rw [Nat.mod_eq_of_lt hl] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ x % M + z % M + c),
        Nat.mod_eq_of_lt (by omega : x % M + z % M + c - M < M)] at h
    omega

private lemma visit_exists (N L A B : ℕ) (hn : 0 < N) (hl : 0 < L) :
    let M := 320*N
    let E := fun q a : ℕ => let r := q*a/L%M; min r (M-1-r)
    ∃ q, 0 < q ∧ q ≤ N*N ∧ max (E q A) (E q B) < 320 := by
  intro M E
  have hm : 0 < M := by dsimp [M]; positivity
  let cell := fun (i : Fin (N*N+1)) (a : ℕ) =>
    (⟨i.val*a/L%M/320, (Nat.div_lt_iff_lt_mul (by decide : 0 < 320)).mpr (by
      rw [mul_comm N 320]
      exact Nat.mod_lt _ hm)⟩ : Fin N)
  let pair := fun i => (cell i A,cell i B)
  have small (i j : Fin (N*N+1)) (hij : i < j) (a : ℕ) (e : cell i a = cell j a) :
      E (j.val-i.val) a < 320 := by
    obtain ⟨c,hc,h⟩ := carry (i.val*a) ((j.val-i.val)*a) L hl
    rw [← Nat.add_mul, Nat.add_sub_of_le (Fin.le_def.mp hij.le)] at h
    exact near_of_cell hm hc h (congrArg Fin.val e)
  have choose (i j : Fin (N*N+1)) (hij : i < j) (e : pair i = pair j) :
      ∃ q, 0 < q ∧ q ≤ N*N ∧ max (E q A) (E q B) < 320 :=
    ⟨j.val-i.val,by omega,by omega,max_lt (small i j hij A (congrArg Prod.fst e))
      (small i j hij B (congrArg Prod.snd e))⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt pair (by simp)
  rcases lt_or_gt_of_ne hne with h|h
  · exact choose i j h he
  · exact choose j i h he.symm

private lemma scale_root (x c d : ℕ) (hc : 0 < c) (hd : 0 < d) :
    Nat.sqrt ((c*x)^2/d) / c = Nat.sqrt (x^2/d) := by
  apply eq_of_forall_le_iff
  intro a
  rw [Nat.le_div_iff_mul_le hc, Nat.le_sqrt, Nat.le_sqrt, Nat.le_div_iff_mul_le hd,
    Nat.le_div_iff_mul_le hd]
  rw [show (a*c)*(a*c)*d = c^2*(a*a*d) by ring, mul_pow, Nat.mul_le_mul_left_iff (by positivity)]

private lemma fold_scale (x c M : ℕ) (hc : 0 < c) (hm : 0 < M) :
    min (x%(c*M)) (c*M-1-x%(c*M)) / c =
      min (x/c%M) (M-1-x/c%M) := by
  let r := x%(c*M)
  have hr : r < c*M := Nat.mod_lt _ (by positivity)
  have hmod : r/c = x/c%M := Nat.mod_mul_right_div_self _ _ _
  have hr' : r/c < M := hmod ▸ Nat.mod_lt _ hm
  have hu := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self (r/c))
  have hl := Nat.div_mul_le_self r c
  have rev : (c*M-1-r)/c = M-1-r/c := by
    have he : (M-1-r/c)*c + c + (r/c)*c = c*M := by
      rw [← Nat.succ_mul, ← add_mul, show (M-1-r/c).succ + r/c = M by omega, mul_comm]
    rw [Nat.succ_mul] at hu
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hc, Nat.succ_mul]
      omega
    · rw [Nat.le_div_iff_mul_le hc]
      omega
  rw [← hmod, ← rev]
  change min r (c*M-1-r) / c = _
  rcases le_total r (c*M-1-r) with h|h
  · rw [min_eq_left h, min_eq_left (Nat.div_le_div_right h)]
  · rw [min_eq_right h, min_eq_right (Nat.div_le_div_right h)]

private lemma coarse (V : ℕ → ℕ) (N q c m : ℕ)
    (hn : 0 < N) (hc : 0 < c) (hm : 0 < m)
    (hV : ∀ d ∈ ({2,3} : Finset ℕ), V d =
      let a := Nat.sqrt (((c*(m*N))*q)^2/d) % (c*(m*N))
      min a (c*(m*N)-1-a)) :
    let e := fun d : ℕ =>
      let r := Nat.sqrt (((m*N)*q)^2/d) % (m*N)
      min r (m*N-1-r)
    max (V 2) (V 3) / c = max (e 2) (e 3) := by
  intro e
  have eq (d : ℕ) (hd : d ∈ ({2,3} : Finset ℕ)) : V d / c = e d := by
    have hp : 0 < d := by simp at hd; omega
    rw [hV d hd]
    dsimp only
    rw [fold_scale _ _ _ hc (by positivity), Nat.mul_assoc c _ q, scale_root _ c d hc hp]
  rw [← eq 2 (by decide), ← eq 3 (by decide)]
  rcases le_total (V 2) (V 3) with h|h
  · rw [max_eq_right h, max_eq_right (Nat.div_le_div_right h)]
  · rw [max_eq_left h, max_eq_left (Nat.div_le_div_right h)]

-- root_bounds and fixed_stride by @MonMothma1ABY, from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/180af0ce4e746dbbd588509991eee7c394863f4f/reductions/oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.lean#L140-L195 (via LTS Wiki)

private lemma root_bounds {d : ℕ} (hd : 0 < d) (y : ℕ) :
    let z := Nat.sqrt (y^2 / d)
    z^2*d ≤ y^2 ∧ y^2 < (z+1)^2*d ∧ z ≤ y := by
  intro z
  have h : z^2*d ≤ y^2 := (Nat.le_div_iff_mul_le hd).mp (by
    rw [sq]
    exact Nat.sqrt_le _)
  refine ⟨h,(Nat.div_lt_iff_lt_mul hd).mp ?_, ?_⟩
  · rw [sq (z+1)]
    exact Nat.lt_succ_sqrt _
  · by_contra! hl
    have h1 : y^2 < z^2 := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mpr hl
    exact h1.not_ge (le_trans (Nat.le_mul_of_pos_right _ hd) h)

private lemma fixed_stride (M H q d : ℕ) (hM : 0 < M) (hH : 0 < H)
    (hq : 0 < q) (h : q ≤ H) (hd : 0 < d) (hd' : d ≤ 3) :
    let L := 16*M*H^2
    let A := Nat.sqrt ((M*L)^2/d)
    q*(A+1) / L = Nat.sqrt ((M*q)^2/d) := by
  intro L A
  let B := Nat.sqrt ((M*q)^2/d)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hA : A^2*d ≤ (M*L)^2 ∧ (M*L)^2 < (A+1)^2*d ∧ A ≤ M*L := root_bounds hd _
  have hB : B^2*d ≤ (M*q)^2 ∧ (M*q)^2 < (B+1)^2*d ∧ B ≤ M*q := root_bounds hd _
  have hlow : (B*L)^2*d < (q*(A+1))^2*d := by
    calc
      _ = B^2*d * L^2 := by ring
      _ ≤ (M*q)^2 * L^2 := Nat.mul_le_mul_right _ hB.1
      _ = (M*L)^2 * q^2 := by ring
      _ < (A+1)^2*d * q^2 := Nat.mul_lt_mul_of_pos_right hA.2.1 (by positivity)
      _ = _ := by ring
  have he : (2*A+1)*d*q^2 < L^2 := by
    calc
      _ ≤ (3*(M*L))*3*H^2 := by
        have hsmall : 2*A+1 ≤ 3*(M*L) := by
          have h₁ := hA.2.2
          have h₂ : 0 < M*L := by positivity
          omega
        gcongr
      _ = 9*M*H^2*L := by ring
      _ < 16*M*H^2*L := by gcongr; norm_num
      _ = L^2 := (sq L).symm
  have hhigh : (q*(A+1))^2*d < ((B+1)*L)^2*d := by
    calc
      _ = A^2*d*q^2 + (2*A+1)*d*q^2 := by ring
      _ < (M*L)^2*q^2 + L^2 := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hA.1) he
      _ = ((M*q)^2+1)*L^2 := by ring
      _ ≤ (B+1)^2*d*L^2 := Nat.mul_le_mul_right _ hB.2.1
      _ = _ := by ring
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hL]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (lt_of_mul_lt_mul_right hhigh (by omega))
  · apply (Nat.le_div_iff_mul_le hL).mpr
    exact ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (lt_of_mul_lt_mul_right hlow (by omega))).le


private lemma conversion :
  let V := fun (k q : ℕ) =>
    let M := 320 * 2^k
    let L := 16 * M * (2^(k+k))^2
    let e := fun d : ℕ =>
      let A := Nat.sqrt ((M*L)^2 / d) + 1
      let r := q*A / L % M
      min r (M-1-r)
    max (e 2) (e 3)
  let F := fun (m k q : ℕ) =>
    let M := m * 2^k
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    max (e 2) (e 3)
  (∀ k, ∃ q, 0 < q ∧ q ≤ 2^(k+k) ∧ V k q < 320) ∧
  (∀ k q, 0 < q → q ≤ 2^(k+k) →
    F 320 k q = V k q ∧ F 5 k q = V k q / 64 ∧ F 1 k q = V k q / 320) := by
  intro V F
  constructor
  · intro k
    let M := 320 * 2^k
    let L := 16 * M * (2^(k+k))^2
    let A := fun d : ℕ => Nat.sqrt ((M*L)^2 / d) + 1
    obtain ⟨q,hq,hu,hv⟩ := visit_exists (2^k) L (A 2) (A 3) (by positivity)
      (by dsimp [L,M]; positivity)
    exact ⟨q,hq,by rwa [pow_add],hv⟩
  intro k q hq hu
  let M := 320 * 2^k
  let E := fun d : ℕ =>
    let r := Nat.sqrt ((M*q)^2/d) % M
    min r (M-1-r)
  have hm : 0 < M := by dsimp [M]; positivity
  have ha := fixed_stride M (2^(k+k)) q 2 hm (by positivity) hq hu (by decide) (by decide)
  have hb := fixed_stride M (2^(k+k)) q 3 hm (by positivity) hq hu (by decide) (by decide)
  have h : V k q = max (E 2) (E 3) := by
    dsimp only [V]
    rw [ha,hb]
  rw [h]
  refine ⟨rfl,?_,?_⟩
  · symm
    apply coarse E (2^k) q 64 5 (by positivity) (by decide) (by decide)
    intro d _
    rw [← mul_assoc 64 5]
    rfl
  · symm
    apply coarse E (2^k) q 320 1 (by positivity) (by decide) (by decide)
    intro d _
    rw [← mul_assoc 320 1]
    rfl

private lemma bucket_iff {H q : ℕ} (hp : 0 < H) (hq : 0 < q) (h : ℕ) :
    (q * 128 - 1) / H + 1 ≤ h ↔ q ≤ h * H / 128 := by
  rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le (by decide : 0 < 128)]
  omega

private lemma firstBucket {H q : ℕ} (hp : 0 < H) (hq : 0 < q) (hu : q ≤ H)
    (V : ℕ → ℕ) (P : ℕ → Prop) (hv : V q < 320)
    (first : ∀ i, 0 < i → i ≤ H → V i < 320 → q ≤ i) :
    (∃ h ∈ Ioc 0 128,
      let S := (Ioc 0 (h * H / 128)).filter (fun i => V i < 320)
      S.Nonempty ∧ ∀ i ∈ S, P i) ↔
    ∀ i, 0 < i → i ≤ ((q * 128 - 1) / H + 1) * H / 128 → V i < 320 → P i := by
  let b := (q * 128 - 1) / H + 1
  have bb : b ≤ 128 := (bucket_iff hp hq 128).mpr (by
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 128)]
    exact hu)
  have qb : q ≤ b * H / 128 := (bucket_iff hp hq b).mp le_rfl
  constructor
  · rintro ⟨h,hh,⟨r,hr⟩,all⟩ i hi hb hV
    obtain ⟨hr,hv'⟩ := mem_filter.mp hr
    obtain ⟨hr0,hr1⟩ := mem_Ioc.mp hr
    have bound : h * H / 128 ≤ H := by
      calc
        _ ≤ 128 * H / 128 := Nat.div_le_div_right (Nat.mul_le_mul_right _ (mem_Ioc.mp hh).2)
        _ = H := Nat.mul_div_cancel_left _ (by decide)
    have hbh := (bucket_iff hp hq h).mpr ((first r hr0 (hr1.trans bound) hv').trans hr1)
    exact all i (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi,hb.trans (Nat.div_le_div_right
      (Nat.mul_le_mul_right H hbh))⟩,hV⟩)
  · intro all
    refine ⟨b,mem_Ioc.mpr ⟨Nat.succ_pos _,bb⟩,⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq,qb⟩,hv⟩⟩,?_⟩
    intro i hi
    obtain ⟨hi,hV⟩ := mem_filter.mp hi
    exact all i (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2 hV


private lemma first_agree {H : ℕ} (p r : ℕ → Prop) (exists_hit : ∃ q, 0 < q ∧ q ≤ H ∧ p q)
    (agree : ∀ q, 0 < q → q ≤ H → (p q ↔ r q)) :
    sInf {q | 0 < q ∧ r q} = sInf {q | 0 < q ∧ p q} := by
  obtain ⟨u,up,ub,hu⟩ := exists_hit
  let P := {q | 0 < q ∧ p q}
  let R := {q | 0 < q ∧ r q}
  have hP : u ∈ P := ⟨up,hu⟩
  have hR : u ∈ R := ⟨up,(agree u up ub).mp hu⟩
  have a : sInf P ∈ P := Nat.sInf_mem ⟨u,hP⟩
  have b : sInf R ∈ R := Nat.sInf_mem ⟨u,hR⟩
  apply le_antisymm
  · exact Nat.sInf_le (s:=R) ⟨a.1,(agree _ a.1 ((Nat.sInf_le hP).trans ub)).mp a.2⟩
  · exact Nat.sInf_le (s:=P) ⟨b.1,(agree _ b.1 ((Nat.sInf_le hR).trans ub)).mpr b.2⟩

private lemma first_data (V F G : ℕ → ℕ) (H : ℕ)
    (hh : ∃ q, 0 < q ∧ q ≤ H ∧ V q < 320)
    (conv : ∀ q, 0 < q → q ≤ H → (F q = V q ∧ G q = V q / 64)) :
    let q := sInf {i | 0 < i ∧ V i < 320}
    let t := F (sInf {i | 0 < i ∧ F i < 320})
    let z := G (sInf {i | 0 < i ∧ G i < 5})
    0 < q ∧ q ≤ H ∧ V q < 320 ∧ t = V q ∧ z = t / 64 := by
  intro q t z
  obtain ⟨u,up,ub,hu⟩ := hh
  have h : u ∈ {i | 0 < i ∧ V i < 320} := ⟨up,hu⟩
  have hq : q ∈ {i | 0 < i ∧ V i < 320} := Nat.sInf_mem ⟨u,h⟩
  have hb : q ≤ H := (Nat.sInf_le h).trans ub
  have hf := first_agree (H:=H) (fun i => V i < 320) (fun i => F i < 320)
    ⟨u,up,ub,hu⟩ (fun i hi hi' => by rw [(conv i hi hi').1])
  have hg := first_agree (H:=H) (fun i => V i < 320) (fun i => G i < 5)
    ⟨u,up,ub,hu⟩ (fun i hi hi' => by rw [(conv i hi hi').2]; omega)
  refine ⟨hq.1,hb,hq.2,?_,?_⟩
  · dsimp only [t]
    rw [hf]
    exact (conv q hq.1 hb).1
  · dsimp only [t,z]
    rw [hf,hg]
    exact (conv q hq.1 hb).2.trans (congrArg (· / 64) (conv q hq.1 hb).1.symm)

private lemma stripe_of_no_tie (H : ℕ) (V U : ℕ → ℕ)
    (hh : ∃ q, 0 < q ∧ q ≤ H ∧ V q < 320)
    (conv : ∀ q, 0 < q → q ≤ H → U q = V q / 320) (P : ℕ → Prop) :
    let q := sInf {i | 0 < i ∧ V i < 320}
    let a := sInf {i | 0 < i ∧ U i = 0}
    let b := fun i : ℕ => (i * 128 - 1) / H
    (¬ (a ≤ H/1024 ∨ ∃ i > a, U i = 0 ∧ b i = b a)) → P (V q) →
    ∃ h ∈ Ioc 0 128,
      let S := (Ioc 0 (h * H / 128)).filter (fun i => V i < 320)
      S.Nonempty ∧ ∀ i ∈ S, H / 1024 < i ∧ P (V i) := by
  intro q a b
  have he : a = q := first_agree (fun i => V i < 320) (fun i => U i = 0) hh
    (fun i hi hi' => by rw [conv i hi hi']; omega)
  rw [he]
  intro clear good
  obtain ⟨u,up,ub,hu⟩ := hh
  have h : u ∈ {i | 0 < i ∧ V i < 320} := ⟨up,hu⟩
  have hq : q ∈ {i | 0 < i ∧ V i < 320} := Nat.sInf_mem ⟨u,h⟩
  have hb : q ≤ H := (Nat.sInf_le h).trans ub
  have hp := up.trans_le ub
  have first (i) (hi : 0 < i) (_ : i ≤ H) (hV : V i < 320) : q ≤ i :=
    Nat.sInf_le (show i ∈ {r | 0 < r ∧ V r < 320} from ⟨hi,hV⟩)
  apply (firstBucket hp hq.1 hb V (fun i => H/1024 < i ∧ P (V i)) hq.2 first).mpr
  intro i hi hi' hv
  have bi : b i + 1 ≤ b q + 1 := (bucket_iff hp hi (b q + 1)).mpr hi'
  have bq : b q + 1 ≤ 128 := (bucket_iff hp hq.1 128).mpr (by
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 128)]
    exact hb)
  have hiH := (bucket_iff hp hi 128).mp (bi.trans bq)
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 128)] at hiH
  have qi := first i hi hiH hv
  rcases qi.eq_or_lt with e | lt
  · rw [← e]
    exact ⟨lt_of_not_ge (fun e => clear (Or.inl e)),good⟩
  · have hiu : U i = 0 := by rw [conv i hi hiH]; omega
    have le : b q ≤ b i := Nat.div_le_div_right (by omega)
    exact False.elim (clear (.inr ⟨i,lt,hiu,by omega⟩))

private lemma mirror {t j : ℕ} (ht : t < 64) (hj : j ∈ ({1,2,4,8,16,32} : Finset ℕ)) :
    (63-t) / j % 2 = 1 ↔ ¬ t / j % 2 = 1 := by
  fin_cases hj <;> norm_num <;> omega

private lemma fold_bit {v j : ℕ}
    (hj : j ∈ ({1,2,4,8,16,32} : Finset ℕ)) :
    v / 64 = 2 ∨ ((if v < 128 then v else 319-v) / j) % 2 = 1 ↔
    v / 64 = 2 ∨ ((if v < 128 then v else 319-v) % 64) / j % 2 = 1 := by
  suffices ∀ t : ℕ, t / j % 2 = (t % 64) / j % 2 by rw [this]
  intro t
  fin_cases hj <;> norm_num <;> omega

private lemma ramp {j : ℕ} (hj : j ∈ ({1,2,4,8,16,32} : Finset ℕ)) :
    0 ≤ ∑ t ∈ range 32, (if t / j % 2 = 1 then - (63-2*(t:ℤ)) else (63-2*(t:ℤ))) := by
  fin_cases hj <;> decide +kernel

private lemma split_sum (f : ℕ → ℤ) :
    ∑ t ∈ range 64, f t = ∑ t ∈ range 32, (f t + f (63-t)) := by
  rw [show 64 = 32+32 by rfl, sum_range_add, sum_add_distrib]
  congr 1
  rw [← sum_range_reflect (fun t => f (32+t)) 32]
  apply sum_congr rfl
  intro t ht
  have := mem_range.mp ht
  exact congrArg f (by omega)

private lemma histogram (C : ℕ → ℤ) (j : ℕ)
    (hj : j ∈ ({1,2,4,8,16,32} : Finset ℕ)) (m d : ℤ) (hd : 0 ≤ d) :
    m * (∑ t ∈ range 64, C t) ≤
      2 * m * (∑ t ∈ range 64, if t/j%2 = 1 then C t else 0) +
      ∑ t ∈ range 32, |m * (C (63-t) - C t) - d * (63-2*(t:ℤ))| := by
  have h := mul_nonneg hd (ramp hj)
  rw [split_sum C, split_sum (fun t => if t/j%2 = 1 then C t else 0)]
  apply le_trans (le_add_of_nonneg_right h)
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have ht' := mem_range.mp ht
  have he := mirror (t:=t) (by omega) hj
  by_cases b : t / j % 2 = 1
  · simp only [if_pos b, if_neg (mt he.mp (not_not.mpr b))]
    linarith [le_abs_self (m * (C (63-t) - C t) - d * (63-2*(t:ℤ)))]
  · simp only [if_neg b, if_pos (he.mpr b)]
    linarith [neg_le_abs (m * (C (63-t) - C t) - d * (63-2*(t:ℤ)))]

private lemma bucketSum (A : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ k ∈ A, f k < 64)
    (p : ℕ → Prop) [DecidablePred p] :
    (∑ t ∈ range 64, if p t then (#(A.filter (fun i => f i = t)) : ℤ) else 0) =
      (#(A.filter (fun i => p (f i))) : ℤ) := by
  rw [← sum_boole, ← sum_fiberwise_of_maps_to
    (s:=A) (t:=range 64) (g:=f) (fun i hi => mem_range.mpr (hf i hi))]
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ _i ∈ A.filter (fun i => f i = t), (if p t then (1:ℤ) else 0) := by
      by_cases h : p t <;> simp [h]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]

private lemma allBuckets (A : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ k ∈ A, f k < 64) :
    (∑ t ∈ range 64, (#(A.filter (fun i => f i = t)) : ℤ)) = A.card := by
  simpa using bucketSum A f hf (fun _ => True)

private lemma countStripes (A : Finset ℕ) (T : ℕ → ℕ) (ex stripe : ℕ → Prop)
    [DecidablePred ex] [DecidablePred stripe]
    (j : ℕ) (hj : j ∈ ({1,2,4,8,16,32} : Finset ℕ))
    (cert : ∀ k, ¬ ex k →
      (T k / 64 = 2 ∨ ((if T k < 128 then T k else 319-T k) / j) % 2 = 1) → stripe k) :
    let core := fun k => T k / 64 = 2
    let f := fun k => (if T k < 128 then T k else 319-T k) % 64
    let C := fun t => (#((A.filter (fun k => ¬ core k)).filter (fun k => f k = t)) : ℤ)
    41 * #A ≤ 200 * #(A.filter core) →
    200 * #(A.filter ex) ≤ 3 * #A →
    (∃ d : ℕ, (∑ t ∈ range 32, |200 * (C (63-t) - C t) - (d:ℤ) * (63-2*(t:ℤ))|) ≤
      3 * (A.card:ℤ)) →
    58 * #A ≤ 100 * #(A.filter stripe) := by
  intro core f C hcore hexc hc
  obtain ⟨d,hd⟩ := hc
  let O := A.filter (fun k => ¬ core k)
  let odd := fun t : ℕ => t / j % 2 = 1
  let B := O.filter (fun k => odd (f k))
  have hf (k) (_ : k ∈ O) : f k < 64 := Nat.mod_lt _ (by decide)
  have hs : (∑ t ∈ range 64, C t) = O.card := allBuckets O f hf
  have hb : (∑ t ∈ range 64, if t / j % 2 = 1 then C t else 0) = B.card :=
    bucketSum O f hf odd
  have h := histogram C j hj 200 d (Int.natCast_nonneg d)
  rw [hs,hb] at h
  have mass : 200 * (O.card:ℤ) ≤ 400 * (B.card:ℤ) + 3 * (A.card:ℤ) :=
    h.trans (add_le_add le_rfl hd)
  have total : #(A.filter core) + O.card = A.card :=
    card_filter_add_card_filter_not core
  have disj : Disjoint (A.filter core) B := by
    apply disjoint_left.mpr
    intro k hk hk'
    exact (mem_filter.mp (mem_filter.mp hk').1).2 (mem_filter.mp hk).2
  have sub : A.filter core ∪ B ⊆ A.filter stripe ∪ A.filter ex := by
    intro k hk
    have hgood : k ∈ A ∧ (core k ∨ odd (f k)) := by
      rcases mem_union.mp hk with hc | hx
      · exact ⟨(mem_filter.mp hc).1,Or.inl (mem_filter.mp hc).2⟩
      · exact ⟨(mem_filter.mp (mem_filter.mp hx).1).1,Or.inr (mem_filter.mp hx).2⟩
    by_cases bad : ex k
    · exact mem_union_right _ (mem_filter.mpr ⟨hgood.1,bad⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hgood.1,cert k bad ((fold_bit hj).mpr hgood.2)⟩)
  have hsize := (card_le_card sub).trans (card_union_le _ _)
  rw [card_union_of_disjoint disj] at hsize
  clear h hd hs hb
  omega

private lemma sufficient (V : ℕ → ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ)
    (hits : ∀ k, ∃ q, 0 < q ∧ q ≤ 2^(k+k) ∧ V k q < 320)
    (conv : ∀ k q, 0 < q → q ≤ 2^(k+k) →
      F 320 k q = V k q ∧ F 5 k q = V k q / 64 ∧ F 1 k q = V k q / 320)
    (h1 :
      let Q := fun k => sInf {q : ℕ | 0 < q ∧ F 5 k q < 5}
      ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
        let A := Ioc (n/2) n
        41 * #A ≤ 200 * #(A.filter (fun k => F 5 k (Q k) = 2)))
    (h2 :
      let Q := fun k => sInf {q : ℕ | 0 < q ∧ F 1 k q = 0}
      let bad := fun (k : ℕ) =>
        let H := 2^(k+k)
        let b := fun i : ℕ => (i*128-1)/H
        Q k ≤ H/1024 ∨ ∃ i > Q k, F 1 k i = 0 ∧ b i = b (Q k)
      ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
        let A := Ioc (n/2) n
        200 * #(A.filter bad) ≤ 3 * #A)
    (h3 :
      let Q := fun k => sInf {q : ℕ | 0 < q ∧ F 320 k q < 320}
      let T := fun k => F 320 k (Q k)
      let f := fun k => (if T k < 128 then T k else 319-T k) % 64
      ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
        let A := Ioc (n/2) n
        let O := A.filter (fun k => ¬ T k / 64 = 2)
        let C := fun t => (#(O.filter (fun k => f k = t)) : ℤ)
        ∃ d : ℕ, (∑ t ∈ range 32, |200 * (C (63-t) - C t) - (d:ℤ) * (63-2*(t:ℤ))|) ≤
          3 * (A.card:ℤ)) :
  let stripe := fun (j k : ℕ) => ∃ h ∈ Ioc 0 128,
    let S := (Ioc 0 (h * 2^(k+k) / 128)).filter (fun q => V k q < 320)
    S.Nonempty ∧ ∀ i ∈ S, 2^(k+k) / 1024 < i ∧
      (V k i / 64 = 2 ∨ ((if V k i < 128 then V k i else 319 - V k i) / j) % 2 = 1)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ j ∈ ({1,2,4,8,16,32} : Finset ℕ),
    29*n ≤ 100 * #((Ioc (n/2) n).filter (stripe j)) := by
  intro stripe
  let Q := fun k => sInf {i : ℕ | 0 < i ∧ V k i < 320}
  let T := fun k => F 320 k (sInf {i : ℕ | 0 < i ∧ F 320 k i < 320})
  let Z := fun k => F 5 k (sInf {i : ℕ | 0 < i ∧ F 5 k i < 5})
  let R := fun k => sInf {i : ℕ | 0 < i ∧ F 1 k i = 0}
  let bad := fun k =>
    let H := 2^(k+k)
    let b := fun i : ℕ => (i*128-1)/H
    R k ≤ H/1024 ∨ ∃ i > R k, F 1 k i = 0 ∧ b i = b (R k)
  have data (k) : 0 < Q k ∧ Q k ≤ 2^(k+k) ∧ V k (Q k) < 320 ∧ T k = V k (Q k) ∧
      Z k = T k / 64 :=
    first_data (V k) (F 320 k) (F 5 k) _ (hits k)
      (fun i hi hi' => ⟨(conv k i hi hi').1,(conv k i hi hi').2.1⟩)
  have core (A : Finset ℕ) :
      A.filter (fun k => T k / 64 = 2) = A.filter (fun k => Z k = 2) := by
    ext k
    rw [mem_filter,mem_filter,(data k).2.2.2.2]
  obtain ⟨B₁,ha⟩ := h1
  obtain ⟨B₂,hb⟩ := h2
  obtain ⟨B₃,hc⟩ := h3
  refine ⟨B₁+B₂+B₃,?_⟩
  intro n hn j hj
  have cert (k) (he : ¬ bad k)
      (hw : T k / 64 = 2 ∨ ((if T k < 128 then T k else 319-T k)/j)%2 = 1) :
      stripe j k := by
    rw [(data k).2.2.2.1] at hw
    exact stripe_of_no_tie _ (V k) (F 1 k) (hits k) (fun i hi hi' => (conv k i hi hi').2.2)
      (fun v => v / 64 = 2 ∨ ((if v < 128 then v else 319-v)/j)%2 = 1) he hw
  apply le_trans _ (countStripes (Ioc (n/2) n) T bad (stripe j) j hj cert
    (by rw [core]; exact ha n (by omega)) (hb n (by omega)) (hc n (by omega)))
  rw [Nat.card_Ioc]
  omega

/-- First visits in the middle fifth, measured at resolution five. -/
def H1 : Prop :=
  let F := fun (k q : ℕ) =>
    let M := 5 * 2^k
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    max (e 2) (e 3)
  let Q := fun k => sInf {q : ℕ | 0 < q ∧ F k q < 5}
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let A := Ioc (n/2) n
    41 * #A ≤ 200 * #(A.filter (fun k => F k (Q k) = 2))

/-- Rare early visits or a tie in the first occupied interval, measured at resolution one. -/
def H2 : Prop :=
  let F := fun (k q : ℕ) =>
    let M := 1 * 2^k
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    max (e 2) (e 3)
  let Q := fun k => sInf {q : ℕ | 0 < q ∧ F k q = 0}
  let bad := fun (k : ℕ) =>
    let H := 2^(k+k)
    let b := fun i : ℕ => (i*128-1)/H
    Q k ≤ H/1024 ∨ ∃ i > Q k, F k i = 0 ∧ b i = b (Q k)
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let A := Ioc (n/2) n
    200 * #(A.filter bad) ≤ 3 * #A

/-- The antisymmetric part of the outer histogram is close in total absolute error to some nonnegative multiple of the linear profile. -/
def H3 : Prop :=
  let F := fun (k q : ℕ) =>
    let M := 320 * 2^k
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    max (e 2) (e 3)
  let Q := fun k => sInf {q : ℕ | 0 < q ∧ F k q < 320}
  let T := fun k => F k (Q k)
  let f := fun k => (if T k < 128 then T k else 319-T k) % 64
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let A := Ioc (n/2) n
    let O := A.filter (fun k => ¬ T k / 64 = 2)
    let C := fun t => (#(O.filter (fun k => f k = t)) : ℤ)
    ∃ d : ℕ, (∑ t ∈ range 32, |200 * (C (63-t) - C t) - (d:ℤ) * (63-2*(t:ℤ))|) ≤
      3 * (A.card:ℤ)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3
  let F := fun (m k q : ℕ) =>
    let M := m * 2^k
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    max (e 2) (e 3)
  exact sufficient _ F conversion.1 conversion.2 h1 h2 h3

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
