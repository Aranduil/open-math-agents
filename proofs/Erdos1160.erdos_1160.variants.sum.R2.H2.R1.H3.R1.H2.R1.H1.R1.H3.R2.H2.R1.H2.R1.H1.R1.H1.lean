import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9289651bcc2e394291182ca34dda2ad0edd8a45b/proofs/Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.lean
-- Credit: @PythonProgrammer77 (https://github.com/lefttosolve2/open-math-agents/pull/410861)
-- この分割で同じ仮定と結論を持つ補題に合わせ、参照するモジュールと定理の型を変更した。

/-!
# Classification of non-abelian finite simple groups of even order at most 150

Proves `OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1.H1`:
for every even non-power-of-two `s ≤ 150`, among any three non-abelian finite simple groups
of order `s`, at least two are isomorphic.

In fact, every non-abelian finite simple group `G` of even non-power-of-two order `s ≤ 150`
has `s = 60` and is isomorphic to `alternatingGroup (Fin 5)`:
1. If `s ≡ 2 (mod 4)` (`s > 2`), left multiplication by an involution gives an odd permutation,
   so `Equiv.Perm.sign` yields a proper normal subgroup of index 2.
2. Any proper subgroup `H` of a non-abelian finite simple group `G` embeds `G` into
   `alternatingGroup (G ⧸ H)`, forcing `2 * Nat.card G ∣ (H.index)!`. Applied to Sylow
   normalizers, this eliminates 26 of the 31 remaining multiples of 4.
3. Element counting on Sylow subgroups eliminates `s = 56` and `s = 132`.
4. For `s = 120`, `n_5 = 6` embeds `G` into `A_6` at index 3, contradicting simplicity of `A_6`.
5. For `s = 144`, `n_3 = 16` forces either pairwise trivial Sylow-3 intersections (leaving a
   unique Sylow 2-subgroup) or an intersection `I` of order 3 whose normalizer of order 18
   contains two distinct Sylow 3-subgroups, impossible since `n_3(N) = 1`.
6. For `s = 60`, either `n_2 = 5` directly or a nontrivial Sylow-2 intersection normalizer
   yields a subgroup of index 5, giving `G ≃* alternatingGroup (Fin 5)`.
-/

namespace EvenSimple150

open Finset
open scoped Classical

private def isPrimeB (p : ℕ) : Bool :=
  2 ≤ p && (List.range p).all (fun d => d < 2 || p % d != 0)

private lemma prime_of_isPrimeB {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun m hm1 hm2 hdvd => ?_⟩
  rcases h.2 m hm2 with hlt | hrem
  · omega
  · exact hrem (Nat.mod_eq_zero_of_dvd hdvd)

private def isPow2B (n : ℕ) : Bool :=
  (List.range 9).any (fun k => n == 2 ^ k)

private def m1Wit (n : ℕ) : ℕ × ℕ :=
  match n with
  | 12 => (2, 2) | 20 => (5, 1) | 24 => (2, 3) | 28 => (7, 1) | 36 => (3, 2)
  | 40 => (2, 3) | 44 => (11, 1) | 48 => (2, 4) | 52 => (13, 1) | 68 => (17, 1)
  | 72 => (3, 2) | 76 => (19, 1) | 80 => (2, 4) | 84 => (7, 1) | 88 => (11, 1)
  | 92 => (23, 1) | 96 => (2, 5) | 100 => (5, 2) | 104 => (13, 1) | 108 => (3, 3)
  | 112 => (2, 4) | 116 => (29, 1) | 124 => (31, 1) | 136 => (17, 1) | 140 => (5, 1)
  | 148 => (37, 1)
  | _ => (0, 0)

private def factDivB (d k : ℕ) : Bool :=
  if 12 ≤ d then true else Nat.factorial d % k == 0

private def checkEven150 (n : ℕ) : Bool :=
  if n % 2 != 0 || n == 0 || isPow2B n then true
  else if n % 4 == 2 then true
  else if n == 56 || n == 60 || n == 120 || n == 132 || n == 144 then true
  else
    let (p, k) := m1Wit n
    let pk := p ^ k
    let m := n / pk
    isPrimeB p && 1 ≤ k && n % pk == 0 && n % (pk * p) != 0 && pk < n &&
      (List.range (m + 1)).all (fun d =>
        d == 0 || m % d != 0 || d % p != 1 || d == 1 || !(factDivB d (2 * n)))

private lemma checkEven150_all : (List.range 151).all checkEven150 = true := by decide

private lemma factDivB_false_not_dvd {d k : ℕ} (h : factDivB d k = false) :
    ¬ (k ∣ Nat.factorial d) := by
  by_cases h12 : 12 ≤ d
  · simp [factDivB, h12] at h
  · simp only [factDivB, h12, ↓reduceIte, beq_eq_false_iff_ne] at h
    exact fun hdvd => h (Nat.mod_eq_zero_of_dvd hdvd)

private lemma even_le_150_cases (n : ℕ) (hle : n ≤ 150) (heven : Even n)
    (hnp2 : ∀ k : ℕ, n ≠ 2 ^ k) (hpos : 0 < n) :
    n % 4 = 2 ∨ n = 56 ∨ n = 60 ∨ n = 120 ∨ n = 132 ∨ n = 144 ∨
    (∃ p k, p.Prime ∧ 1 ≤ k ∧ p ^ k ∣ n ∧ ¬ (p ^ (k + 1) ∣ n) ∧ p ^ k < n ∧
      ∀ d, d ∣ (n / p ^ k) → d % p = 1 → (2 * n ∣ Nat.factorial d) → d = 1) := by
  have hc : checkEven150 n = true :=
    List.all_eq_true.mp checkEven150_all n (List.mem_range.mpr (by omega))
  have hmod2 : (n % 2 != 0) = false := by
    rw [Nat.even_iff] at heven; simp [heven]
  have hne0 : (n == 0) = false := by simp [hpos.ne']
  have hnp2b : isPow2B n = false := by
    unfold isPow2B
    rw [List.any_eq_false]
    intro k _
    simp [hnp2 k]
  unfold checkEven150 at hc
  rw [hmod2, hne0, hnp2b] at hc
  simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hc
  by_cases h4 : n % 4 = 2
  · exact Or.inl h4
  · have h4b : (n % 4 == 2) = false := by simp [h4]
    rw [h4b] at hc
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    by_cases hsp : n = 56 ∨ n = 60 ∨ n = 120 ∨ n = 132 ∨ n = 144
    · rcases hsp with rfl | rfl | rfl | rfl | rfl <;> tauto
    · have hspb : (n == 56 || n == 60 || n == 120 || n == 132 || n == 144) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        tauto
      rw [hspb] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true'] at hc
      right; right; right; right; right; right
      refine ⟨(m1Wit n).1, (m1Wit n).2, prime_of_isPrimeB hc.1.1.1.1.1, hc.1.1.1.1.2,
        Nat.dvd_of_mod_eq_zero hc.1.1.1.2, ?_, hc.1.2, ?_⟩
      · intro hd
        rw [pow_succ] at hd
        exact hc.1.1.2 (Nat.mod_eq_zero_of_dvd hd)
      · intro d hdvd hdm hfact
        have hmpos : 0 < n / (m1Wit n).1 ^ (m1Wit n).2 :=
          Nat.div_pos hc.1.2.le (pow_pos (prime_of_isPrimeB hc.1.1.1.1.1).pos _)
        have hd_le : d ≤ n / (m1Wit n).1 ^ (m1Wit n).2 := Nat.le_of_dvd hmpos hdvd
        have hd_ne0 : d ≠ 0 := fun h0 => hmpos.ne' (zero_dvd_iff.mp (h0 ▸ hdvd))
        have hall := hc.2 d (by omega)
        rcases hall with (((h0 | hnd) | hnm) | h1) | hnf
        · exact absurd h0 hd_ne0
        · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hnd
        · exact absurd hdm hnm
        · exact h1
        · exact absurd hfact (factDivB_false_not_dvd hnf)

private lemma embed_alt_of_proper_subgroup {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (H : Subgroup G) [Fintype (G ⧸ H)] (hne : H ≠ ⊤) :
    ∃ ψ : G →* alternatingGroup (G ⧸ H), Function.Injective ψ := by
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have hker_ne_top : φ.ker ≠ ⊤ := by
    intro htop
    apply hne
    rw [eq_top_iff]
    intro g _
    have hmem : g ∈ φ.ker := by rw [htop]; trivial
    have hfix : φ g (QuotientGroup.mk (1 : G)) = QuotientGroup.mk (1 : G) := by
      rw [MonoidHom.mem_ker.mp hmem]; rfl
    change QuotientGroup.mk (g * (1 : G)) = QuotientGroup.mk (1 : G) at hfix
    rw [mul_one, QuotientGroup.eq] at hfix
    simpa using hfix
  have hker_bot : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance).resolve_right hker_ne_top
  have hφ_inj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker_bot
  let sgn : G →* ℤˣ := Equiv.Perm.sign.comp φ
  have hsgn_top : sgn.ker = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal sgn.ker inferInstance with hbot | htop
    · exfalso
      have hinj : Function.Injective sgn := (MonoidHom.ker_eq_bot_iff sgn).mp hbot
      apply hnc
      refine ⟨⟨fun a b => hinj ?_⟩⟩
      rw [map_mul, map_mul, mul_comm]
    · exact htop
  have hmem_alt : ∀ g : G, φ g ∈ alternatingGroup (G ⧸ H) := by
    intro g
    rw [Equiv.Perm.mem_alternatingGroup]
    have hg : g ∈ sgn.ker := by rw [hsgn_top]; trivial
    exact MonoidHom.mem_ker.mp hg
  refine ⟨φ.codRestrict (alternatingGroup (G ⧸ H)) hmem_alt, ?_⟩
  intro a b hab
  exact hφ_inj (congrArg Subtype.val hab)

private lemma two_mul_card_dvd_index_fact {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (H : Subgroup G) (hne : H ≠ ⊤) :
    2 * Nat.card G ∣ Nat.factorial H.index := by
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  obtain ⟨ψ, hψ_inj⟩ := embed_alt_of_proper_subgroup hnc H hne
  have hcard_range : Nat.card ψ.range = Nat.card G :=
    Nat.card_congr (Equiv.ofBijective ψ.rangeRestrict
      ⟨fun a b h => hψ_inj (Subtype.ext_iff.mp h), ψ.rangeRestrict_surjective⟩).symm
  have hdvd_alt : Nat.card G ∣ Nat.card (alternatingGroup (G ⧸ H)) := by
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card ψ.range
  have hidx_gt1 : 1 < H.index := by
    have hpos : 0 < H.index := Nat.card_pos
    have hne1 : H.index ≠ 1 := fun h1 => hne (Subgroup.index_eq_one.mp h1)
    omega
  have hq_card : Nat.card (G ⧸ H) = H.index := rfl
  have _ : Nontrivial (G ⧸ H) := by
    rw [Nat.card_eq_fintype_card] at hq_card
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have halt_mul : 2 * Nat.card (alternatingGroup (G ⧸ H)) = Nat.factorial H.index := by
    have h := Subgroup.index_mul_card (alternatingGroup (G ⧸ H))
    rw [alternatingGroup.index_eq_two] at h
    rw [h, Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hq_card]
  rw [← halt_mul]
  exact mul_dvd_mul_left 2 hdvd_alt

private lemma iso_A5_of_index_five {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (h60 : Nat.card G = 60)
    (H : Subgroup G) (hidx : H.index = 5) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hne : H ≠ ⊤ := fun ht => by rw [ht, Subgroup.index_top] at hidx; omega
  obtain ⟨ψ, hψ_inj⟩ := embed_alt_of_proper_subgroup hnc H hne
  have hq5 : Fintype.card (G ⧸ H) = 5 := by
    rw [← Nat.card_eq_fintype_card]; exact hidx
  have _ : Nontrivial (G ⧸ H) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have halt60 : Nat.card (alternatingGroup (G ⧸ H)) = 60 := by
    have h := Subgroup.index_mul_card (alternatingGroup (G ⧸ H))
    rw [alternatingGroup.index_eq_two] at h
    have hperm : Nat.card (Equiv.Perm (G ⧸ H)) = Nat.factorial 5 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, hq5]
    rw [hperm] at h
    have hf : Nat.factorial 5 = 120 := by decide
    omega
  let _ : Fintype G := Fintype.ofFinite G
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h60, halt60]⟩
  let e1 : G ≃* alternatingGroup (G ⧸ H) := MulEquiv.ofBijective ψ hbij
  let eQ : (G ⧸ H) ≃ Fin 5 := Fintype.equivFinOfCardEq hq5
  let eAlt : alternatingGroup (G ⧸ H) ≃* alternatingGroup (Fin 5) :=
    { toFun := fun x => ⟨eQ.permCongr x.1, by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
        exact Equiv.Perm.mem_alternatingGroup.mp x.2⟩
      invFun := fun y => ⟨eQ.symm.permCongr y.1, by
        rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr]
        exact Equiv.Perm.mem_alternatingGroup.mp y.2⟩
      left_inv := fun x => Subtype.ext (by ext a; simp)
      right_inv := fun y => Subtype.ext (by ext a; simp)
      map_mul' := fun x y => Subtype.ext (by ext a; simp) }
  exact ⟨e1.trans eAlt⟩

private lemma not_simple_of_two_exactly_divides {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hmod4 : Nat.card G % 4 = 2) (hgt2 : 2 < Nat.card G) : False := by
  let _ : Fintype G := Fintype.ofFinite G
  have h2dvd : 2 ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]; omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := G) 2 h2dvd
  have hne1 : g ≠ 1 := by
    intro h1; subst h1; simp at hg
  have hg2 : g * g = 1 := by
    have h := pow_orderOf_eq_one g
    rw [hg, sq] at h
    exact h
  let rel : Setoid G :=
    { r := fun x y => x = y ∨ x = g * y
      iseqv :=
        { refl := fun _ => Or.inl rfl
          symm := by
            rintro x y (rfl | rfl)
            · exact Or.inl rfl
            · right; rw [← mul_assoc, hg2, one_mul]
          trans := by
            rintro x y z (rfl | rfl) (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · left; rw [← mul_assoc, hg2, one_mul] } }
  let Q := Quotient rel
  let _ : Fintype Q := Fintype.ofFinite Q
  let rep : Q → G := fun q => Quotient.out q
  have hrep_eq : ∀ q : Q, Quotient.mk rel (rep q) = q := fun q => Quotient.out_eq q
  let e : Q × Bool ≃ G :=
    { toFun := fun qb => if qb.2 then g * rep qb.1 else rep qb.1
      invFun := fun x =>
        (Quotient.mk rel x, decide (x = g * rep (Quotient.mk rel x)))
      left_inv := by
        rintro ⟨q, b⟩
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, hrep_eq]
          have hne : rep q ≠ g * rep q := by
            intro heq
            have : (1 : G) * rep q = g * rep q := by simpa using heq
            exact hne1 (mul_right_cancel this).symm
          simp only [hne, decide_false]
        · simp only [↓reduceIte]
          have hq : Quotient.mk rel (g * rep q) = q :=
            (Quotient.sound (Or.inr rfl)).trans (hrep_eq q)
          rw [hq]
          simp only [decide_true]
      right_inv := by
        intro x
        have hrel : rel.r x (rep (Quotient.mk rel x)) :=
          Quotient.exact (hrep_eq (Quotient.mk rel x)).symm
        change (if decide (x = g * rep (Quotient.mk rel x)) then
          g * rep (Quotient.mk rel x) else rep (Quotient.mk rel x)) = x
        by_cases hx : x = g * rep (Quotient.mk rel x)
        · rw [decide_eq_true hx]; simp only [↓reduceIte]; exact hx.symm
        · rw [decide_eq_false hx]; simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hrel with heq | heq
          · exact heq.symm
          · exact absurd heq hx }
  have hm_eq : 2 * Fintype.card Q = Fintype.card G := by
    have hc := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_bool] at hc
    omega
  have hm_odd : Odd (Fintype.card Q) := by
    rw [Nat.odd_iff]
    rw [Nat.card_eq_fintype_card] at hmod4
    omega
  let σ : Equiv.Perm (Q × Bool) :=
    { toFun := fun qb => (qb.1, !qb.2)
      invFun := fun qb => (qb.1, !qb.2)
      left_inv := fun ⟨q, b⟩ => by cases b <;> rfl
      right_inv := fun ⟨q, b⟩ => by cases b <;> rfl }
  have hconj : MulAction.toPermHom G G g = e.permCongr σ := by
    ext x
    change g * x = e (σ (e.symm x))
    set qb := e.symm x
    have hx : x = e qb := (e.apply_symm_apply x).symm
    rw [hx]
    rcases qb with ⟨q, b⟩
    cases b
    · simp [e, σ]
    · simp [e, σ, ← mul_assoc, hg2]
  let sw : Q → Equiv.Perm (Q × Bool) := fun q => Equiv.swap (q, false) (q, true)
  have hcomm_univ : Set.Pairwise (↑(Finset.univ : Finset Q)) (Function.onFun Commute sw) := by
    intro a _ b _ hab
    apply Equiv.Perm.Disjoint.commute
    intro p
    by_cases h1 : p = (a, false) ∨ p = (a, true)
    · right
      have hne1 : p ≠ (b, false) := by rcases h1 with rfl | rfl <;> simp [hab]
      have hne2 : p ≠ (b, true) := by rcases h1 with rfl | rfl <;> simp [hab]
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · left
      push Not at h1
      exact Equiv.swap_apply_of_ne_of_ne h1.1 h1.2
  have hswap_prod : ∀ S : Finset Q, ∀ qb : Q × Bool,
      (S.noncommProd sw (hcomm_univ.mono (Finset.coe_subset.mpr (Finset.subset_univ S)))) qb =
      if qb.1 ∈ S then (qb.1, !qb.2) else qb := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro qb; simp
    | @insert a s has ih =>
      intro qb
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ has]
      change sw a ((s.noncommProd sw _) qb) = _
      rw [ih qb]
      by_cases hqs : qb.1 ∈ s
      · have hne : qb.1 ≠ a := fun h => has (h ▸ hqs)
        simp only [hqs, ↓reduceIte, Finset.mem_insert, hne, false_or]
        exact Equiv.swap_apply_of_ne_of_ne (by simp [hne]) (by simp [hne])
      · simp only [hqs, ↓reduceIte, Finset.mem_insert, or_false]
        by_cases hqa : qb.1 = a
        · subst hqa
          simp only [↓reduceIte, sw]
          rcases qb with ⟨q, b⟩
          cases b <;> simp
        · simp only [hqa, ↓reduceIte, sw]
          exact Equiv.swap_apply_of_ne_of_ne (fun h => hqa (congrArg Prod.fst h))
            (fun h => hqa (congrArg Prod.fst h))
  have hσ_eq : σ = Finset.univ.noncommProd sw hcomm_univ := by
    apply Equiv.ext
    intro qb
    rw [hswap_prod]
    simp [σ]
  have hsgn_σ : Equiv.Perm.sign σ = -1 := by
    rw [hσ_eq, map_noncommProd]
    have h1 : ∀ q ∈ (Finset.univ : Finset Q), Equiv.Perm.sign (sw q) = (-1 : ℤˣ) := by
      intro q _
      exact Equiv.Perm.sign_swap (by simp)
    rw [Finset.noncommProd_eq_prod, Finset.prod_congr rfl h1, Finset.prod_const, Finset.card_univ]
    exact hm_odd.neg_one_pow
  let ψ : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  have hψg : ψ g = -1 := by
    change Equiv.Perm.sign (MulAction.toPermHom G G g) = -1
    rw [hconj, Equiv.Perm.sign_permCongr, hsgn_σ]
  have hker_ne_top : ψ.ker ≠ ⊤ := by
    intro htop
    have hg_ker : g ∈ ψ.ker := by rw [htop]; trivial
    have h1 : ψ g = 1 := MonoidHom.mem_ker.mp hg_ker
    rw [hψg] at h1
    exact absurd h1 (by decide)
  have hker_bot : ψ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker inferInstance).resolve_right hker_ne_top
  have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hker_bot
  have hle2 : Fintype.card G ≤ Fintype.card ℤˣ := Fintype.card_le_of_injective ψ hψ_inj
  have hz2 : Fintype.card ℤˣ = 2 := by decide
  rw [Nat.card_eq_fintype_card] at hgt2
  omega

private lemma card_filter_subgroup {G : Type} [Group G] [Fintype G] (H : Subgroup G) :
    (Finset.univ.filter (fun x : G => x ∈ H)).card = Nat.card H := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun x : G => x ∈ H)).symm

private lemma card_inf_lt_of_ne_sylow {G : Type} [Group G] [Fintype G]
    {p : ℕ} {P Q : Sylow p G} (hne : P ≠ Q)
    (heq : Nat.card (P : Subgroup G) = Nat.card (Q : Subgroup G)) :
    Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) < Nat.card (P : Subgroup G) := by
  rw [← card_filter_subgroup, ← card_filter_subgroup]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun x hx => by
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2.1⟩, fun heqF => hne (Sylow.ext ?_)⟩
  have hle : (P : Subgroup G) ≤ (Q : Subgroup G) := by
    intro x hxP
    have hxI : x ∈ Finset.univ.filter (fun y : G => y ∈ ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G)) := by
      rw [heqF, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hxP⟩
    exact (Finset.mem_filter.mp hxI).2.2
  exact Subgroup.eq_of_le_of_card_ge hle heq.ge

private lemma sylow_facts {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G)
    (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k)
    (hdvd : p ^ k ∣ Nat.card G) (hndvd : ¬ p ^ (k + 1) ∣ Nat.card G)
    (hlt : p ^ k < Nat.card G) :
    Nat.card (Sylow p G) ∣ (Nat.card G / p ^ k) ∧
    Nat.card (Sylow p G) % p = 1 ∧
    1 < Nat.card (Sylow p G) ∧
    2 * Nat.card G ∣ Nat.factorial (Nat.card (Sylow p G)) ∧
    ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p ^ k := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hfac : (Nat.card G).factorization p = k := by
    have hge : k ≤ (Nat.card G).factorization p :=
      (hp.pow_dvd_iff_le_factorization hpos.ne').mp hdvd
    have hlt' : ¬ (k + 1 ≤ (Nat.card G).factorization p) :=
      fun h => hndvd ((hp.pow_dvd_iff_le_factorization hpos.ne').mpr h)
    omega
  have hPcard : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p ^ k := by
    intro P
    rw [Sylow.card_eq_multiplicity P, hfac]
  obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow p G))
  have hidx : (P0 : Subgroup G).index = Nat.card G / p ^ k := by
    have hlag := Subgroup.card_mul_index (P0 : Subgroup G)
    rw [hPcard P0] at hlag
    exact Nat.eq_div_of_mul_eq_right (pow_pos hp.pos k).ne' hlag
  have hsdvd : Nat.card (Sylow p G) ∣ Nat.card G / p ^ k := by
    rw [← hidx]; exact Sylow.card_dvd_index P0
  have hsmod : Nat.card (Sylow p G) % p = 1 := by
    have hm := card_sylow_modEq_one p G
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hm
    exact hm
  have hs_ne1 : Nat.card (Sylow p G) ≠ 1 := by
    intro hs1
    let _ : Fintype (Sylow p G) := Fintype.ofFinite _
    have : Subsingleton (Sylow p G) := by
      rw [Nat.card_eq_fintype_card] at hs1
      exact Fintype.card_le_one_iff_subsingleton.mp hs1.le
    have hnorm : (P0 : Subgroup G).Normal := Sylow.normal_of_subsingleton P0
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P0 : Subgroup G) hnorm with hbot | htop
    · have h1 : Nat.card (P0 : Subgroup G) = 1 := by rw [hbot]; exact Subgroup.card_bot
      rw [hPcard P0] at h1
      have : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      omega
    · have htop_c : Nat.card (P0 : Subgroup G) = Nat.card G := by rw [htop]; exact Subgroup.card_top
      rw [hPcard P0] at htop_c; omega
  have hs_pos : 0 < Nat.card (Sylow p G) := Nat.card_pos
  have hs_gt1 : 1 < Nat.card (Sylow p G) := by omega
  have hN_idx : (Subgroup.normalizer (P0 : Set G)).index = Nat.card (Sylow p G) :=
    (Sylow.card_eq_index_normalizer P0).symm
  have hN_ne_top : Subgroup.normalizer (P0 : Set G) ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hN_idx
    omega
  have hfact := two_mul_card_dvd_index_fact hnc (Subgroup.normalizer (P0 : Set G)) hN_ne_top
  rw [hN_idx] at hfact
  exact ⟨hsdvd, hsmod, hs_gt1, hfact, hPcard⟩

private lemma card_order_prime_ge {G : Type} [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime)
    (hPcard : ∀ P : Sylow p G, Nat.card (P : Subgroup G) = p) :
    Nat.card (Sylow p G) * (p - 1) ≤ (Finset.univ.filter (fun x : G => orderOf x = p)).card := by
  let _ : Fintype (Sylow p G) := Fintype.ofFinite _
  let A := Σ P : Sylow p G, {x : (P : Subgroup G) // x.1 ≠ 1}
  let f : A → G := fun px => px.2.1.1
  have hf_mem : ∀ px : A, f px ∈ Finset.univ.filter (fun x : G => orderOf x = p) := by
    rintro ⟨P, ⟨x, hxP⟩, hxne⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hdvd : orderOf x ∣ p := by
      have h1 : orderOf (⟨x, hxP⟩ : (P : Subgroup G)) ∣ Nat.card (P : Subgroup G) :=
        orderOf_dvd_natCard _
      rw [hPcard P, Subgroup.orderOf_mk] at h1
      exact h1
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact absurd (orderOf_eq_one_iff.mp h1) hxne
    · exact hp'
  have hf_inj : Function.Injective f := by
    rintro ⟨P, ⟨x, hxP⟩, hxne⟩ ⟨Q, ⟨y, hyQ⟩, hyne⟩ hxy
    dsimp only [f] at hxy
    subst hxy
    have hPQ : P = Q := by
      by_contra hne
      have hcard_lt : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) < p := by
        have h1 := card_inf_lt_of_ne_sylow hne (by rw [hPcard P, hPcard Q])
        rwa [hPcard P] at h1
      have hcard_dvd : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∣ p := by
        have h1 : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∣ Nat.card (P : Subgroup G) :=
          Subgroup.card_dvd_of_le inf_le_left
        rwa [hPcard P] at h1
      have hcard1 : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = 1 := by
        rcases hp.eq_one_or_self_of_dvd _ hcard_dvd with h1 | hp'
        · exact h1
        · omega
      have hx_in : x ∈ ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) := ⟨hxP, hyQ⟩
      have hbot : ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) = ⊥ :=
        (Subgroup.card_eq_one).mp hcard1
      rw [hbot, Subgroup.mem_bot] at hx_in
      exact hxne hx_in
    subst hPQ
    rfl
  have hcardA : Fintype.card A = Nat.card (Sylow p G) * (p - 1) := by
    rw [Fintype.card_sigma, Nat.card_eq_fintype_card]
    have hfiber : ∀ P : Sylow p G, Fintype.card {x : (P : Subgroup G) // x.1 ≠ 1} = p - 1 := by
      intro P
      have hP : Fintype.card (P : Subgroup G) = p := by
        rw [← Nat.card_eq_fintype_card]; exact hPcard P
      have heq := Fintype.card_subtype_compl (fun x : (P : Subgroup G) => x = 1)
      have hsub : Fintype.card {x : (P : Subgroup G) // x.1 ≠ 1} =
          Fintype.card {x : (P : Subgroup G) // x ≠ 1} :=
        Fintype.card_congr (Equiv.subtypeEquivRight (fun x =>
          ⟨fun h heq => h (congrArg Subtype.val heq), fun h heq => h (Subtype.ext heq)⟩))
      rw [hsub, heq, hP]
      have h1 : Fintype.card {x : (P : Subgroup G) // x = 1} = 1 := Fintype.card_unique
      rw [h1]
    rw [Finset.sum_congr rfl (fun P _ => hfiber P), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← hcardA]
  calc Fintype.card A
      = (Finset.univ.image f).card := (Finset.card_image_of_injective Finset.univ hf_inj).symm
    _ ≤ (Finset.univ.filter (fun x : G => orderOf x = p)).card :=
        Finset.card_le_card (fun y hy => by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
          exact hf_mem a)

private lemma card_two_sylow_union {G : Type} [Group G] [Fintype G]
    (q k : ℕ) (hq : q.Prime) (hk : 1 ≤ k)
    (P Q : Sylow q G) (hne : P ≠ Q)
    (hP : Nat.card (P : Subgroup G) = q ^ k) (hQ : Nat.card (Q : Subgroup G) = q ^ k) :
    q ^ k + q ^ (k - 1) * (q - 1) ≤
      (Finset.univ.filter (fun x : G => x ∈ (P : Subgroup G) ∨ x ∈ (Q : Subgroup G))).card := by
  let sP : Finset G := Finset.univ.filter (fun x => x ∈ (P : Subgroup G))
  let sQ : Finset G := Finset.univ.filter (fun x => x ∈ (Q : Subgroup G))
  have hsP : sP.card = q ^ k := by rw [card_filter_subgroup, hP]
  have hsQ : sQ.card = q ^ k := by rw [card_filter_subgroup, hQ]
  have hinter_eq : (sP ∩ sQ).card = Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) := by
    rw [← card_filter_subgroup]
    congr 1; ext x; simp [sP, sQ]
  have hlt : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) < q ^ k := by
    rw [← hP]; exact card_inf_lt_of_ne_sylow hne (by rw [hP, hQ])
  have hdvd : Nat.card ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) ∣ q ^ k := by
    rw [← hP]; exact Subgroup.card_dvd_of_le inf_le_left
  obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow hq).mp hdvd
  have hjlt : j < k := by
    by_contra hge
    have hje : j = k := by omega
    rw [hje] at hjeq; omega
  have hinter_le : (sP ∩ sQ).card ≤ q ^ (k - 1) := by
    rw [hinter_eq, hjeq]
    exact Nat.pow_le_pow_right hq.pos (by omega)
  have hunion : sP ∪ sQ = Finset.univ.filter (fun x : G => x ∈ (P : Subgroup G) ∨ x ∈ (Q : Subgroup G)) := by
    ext x; simp [sP, sQ]
  rw [← hunion]
  have hiu := Finset.card_union_add_card_inter sP sQ
  have hqk : q ^ k = q ^ (k - 1) * q := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hq1 : q ^ (k - 1) * (q - 1) + q ^ (k - 1) = q ^ k := by
    rw [hqk, ← mul_add_one, show q - 1 + 1 = q by have := hq.two_le; omega]
  omega

private lemma not_simple_56 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (h56 : Nat.card G = 56) : False := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨hd7, hm7, hg7, _, hP7⟩ := sylow_facts hnc 7 1 (by decide) (by omega)
    (by rw [h56]; decide) (by rw [h56]; decide) (by rw [h56]; omega)
  rw [h56] at hd7
  have hn7 : Nat.card (Sylow 7 G) = 8 := by
    have hle8 : Nat.card (Sylow 7 G) ≤ 8 := Nat.le_of_dvd (by decide) hd7
    interval_cases h : Nat.card (Sylow 7 G) <;> simp_all
  obtain ⟨_, _, hg2, _, hP2⟩ := sylow_facts hnc 2 3 (by decide) (by omega)
    (by rw [h56]; decide) (by rw [h56]; decide) (by rw [h56]; omega)
  let _ : Fintype (Sylow 2 G) := Fintype.ofFinite _
  have : Nontrivial (Sylow 2 G) := by
    rw [Nat.card_eq_fintype_card] at hg2
    exact Fintype.one_lt_card_iff_nontrivial.mp hg2
  obtain ⟨P, Q, hPQ⟩ := exists_pair_ne (Sylow 2 G)
  have hc7 := card_order_prime_ge (G := G) 7 (by decide) (by simpa using hP7)
  rw [hn7] at hc7
  have hc2 := card_two_sylow_union 2 3 (by decide) (by omega) P Q hPQ (hP2 P) (hP2 Q)
  let S7 := Finset.univ.filter (fun x : G => orderOf x = 7)
  let S2 := Finset.univ.filter (fun x : G => x ∈ (P : Subgroup G) ∨ x ∈ (Q : Subgroup G))
  have hdisj : Disjoint S7 S2 := by
    rw [Finset.disjoint_left]
    intro x hx7 hx2
    have ho7 : orderOf x = 7 := (Finset.mem_filter.mp hx7).2
    have hor := (Finset.mem_filter.mp hx2).2
    have hd8 : orderOf x ∣ 8 := by
      rcases hor with hxP | hxQ
      · have h := orderOf_dvd_natCard (⟨x, hxP⟩ : (P : Subgroup G))
        rw [hP2 P, Subgroup.orderOf_mk] at h; exact h
      · have h := orderOf_dvd_natCard (⟨x, hxQ⟩ : (Q : Subgroup G))
        rw [hP2 Q, Subgroup.orderOf_mk] at h; exact h
    rw [ho7] at hd8
    exact absurd hd8 (by decide)
  have hle56 : (S7 ∪ S2).card ≤ 56 := by
    have h := Finset.card_le_univ (S7 ∪ S2)
    rw [← Nat.card_eq_fintype_card, h56] at h
    exact h
  rw [Finset.card_union_of_disjoint hdisj] at hle56
  have h48 : 48 ≤ S7.card := hc7
  have h12 : 12 ≤ S2.card := hc2
  omega

private lemma not_simple_132 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (h132 : Nat.card G = 132) : False := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨hd11, hm11, hg11, _, hP11⟩ := sylow_facts hnc 11 1 (by decide) (by omega)
    (by rw [h132]; decide) (by rw [h132]; decide) (by rw [h132]; omega)
  rw [h132] at hd11
  have hn11 : Nat.card (Sylow 11 G) = 12 := by
    have hle12 : Nat.card (Sylow 11 G) ≤ 12 := Nat.le_of_dvd (by decide) hd11
    interval_cases h : Nat.card (Sylow 11 G) <;> simp_all
  obtain ⟨hd3, hm3, hg3, hf3, hP3⟩ := sylow_facts hnc 3 1 (by decide) (by omega)
    (by rw [h132]; decide) (by rw [h132]; decide) (by rw [h132]; omega)
  rw [h132] at hd3 hf3
  have hn3 : 22 ≤ Nat.card (Sylow 3 G) := by
    by_contra hlt22
    interval_cases h : Nat.card (Sylow 3 G) <;> simp_all
    all_goals exact absurd hf3 (by decide)
  have hc11 := card_order_prime_ge (G := G) 11 (by decide) (by simpa using hP11)
  rw [hn11] at hc11
  have hc3 := card_order_prime_ge (G := G) 3 (by decide) (by simpa using hP3)
  let S11 := Finset.univ.filter (fun x : G => orderOf x = 11)
  let S3 := Finset.univ.filter (fun x : G => orderOf x = 3)
  have hdisj : Disjoint S11 S3 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hle132 : (S11 ∪ S3).card ≤ 132 := by
    have h := Finset.card_le_univ (S11 ∪ S3)
    rw [← Nat.card_eq_fintype_card, h132] at h
    exact h
  rw [Finset.card_union_of_disjoint hdisj] at hle132
  have h120 : 120 ≤ S11.card := hc11
  have h44 : 44 ≤ S3.card := by
    have : 22 * (3 - 1) ≤ Nat.card (Sylow 3 G) * (3 - 1) := Nat.mul_le_mul_right _ hn3
    exact this.trans hc3
  omega

private lemma not_simple_120 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (h120 : Nat.card G = 120) : False := by
  obtain ⟨hd5, hm5, hg5, hf5, _⟩ := sylow_facts hnc 5 1 (by decide) (by omega)
    (by rw [h120]; decide) (by rw [h120]; decide) (by rw [h120]; omega)
  rw [h120] at hd5 hf5
  have hn5 : Nat.card (Sylow 5 G) = 6 := by
    have hle24 : Nat.card (Sylow 5 G) ≤ 24 := Nat.le_of_dvd (by decide) hd5
    interval_cases h : Nat.card (Sylow 5 G) <;> simp_all
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow 5 G))
  let N := Subgroup.normalizer (P0 : Set G)
  have hN_idx : N.index = 6 := by
    rw [← Sylow.card_eq_index_normalizer P0, hn5]
  have hN_ne : N ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hN_idx; omega
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  obtain ⟨ψ, hψ_inj⟩ := embed_alt_of_proper_subgroup hnc N hN_ne
  have hq6 : Nat.card (G ⧸ N) = 6 := hN_idx
  have _ : IsSimpleGroup (alternatingGroup (G ⧸ N)) :=
    alternatingGroup.isSimpleGroup (by omega)
  have _ : Nontrivial (G ⧸ N) := by
    rw [Nat.card_eq_fintype_card] at hq6
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have halt360 : Nat.card (alternatingGroup (G ⧸ N)) = 360 := by
    have h := Subgroup.index_mul_card (alternatingGroup (G ⧸ N))
    rw [alternatingGroup.index_eq_two] at h
    have hperm : Nat.card (Equiv.Perm (G ⧸ N)) = Nat.factorial 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hq6]
    rw [hperm] at h
    have hf6 : Nat.factorial 6 = 720 := by decide
    omega
  have hr120 : Nat.card ψ.range = 120 := by
    rw [← h120]
    exact Nat.card_congr (Equiv.ofBijective ψ.rangeRestrict
      ⟨fun a b h => hψ_inj (Subtype.ext_iff.mp h), ψ.rangeRestrict_surjective⟩).symm
  have hr_idx : ψ.range.index = 3 := by
    have h := Subgroup.index_mul_card ψ.range
    rw [hr120, halt360] at h
    omega
  have hr_ne : ψ.range ≠ ⊤ := fun h => by rw [h, Subgroup.index_top] at hr_idx; omega
  let A := alternatingGroup (G ⧸ N)
  let _ : Fintype (A ⧸ ψ.range) := Fintype.ofFinite _
  let ρ : A →* Equiv.Perm (A ⧸ ψ.range) := MulAction.toPermHom A (A ⧸ ψ.range)
  have hρ_ne : ρ.ker ≠ ⊤ := by
    intro htop
    apply hr_ne
    rw [eq_top_iff]
    intro a _
    have hmem : a ∈ ρ.ker := by rw [htop]; trivial
    have hfix : ρ a (QuotientGroup.mk (1 : A)) = QuotientGroup.mk (1 : A) := by
      rw [MonoidHom.mem_ker.mp hmem]; rfl
    change QuotientGroup.mk (a * (1 : A)) = QuotientGroup.mk (1 : A) at hfix
    rw [mul_one, QuotientGroup.eq] at hfix
    simpa using hfix
  have hρ_bot : ρ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal ρ.ker inferInstance).resolve_right hρ_ne
  have hρ_inj : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff ρ).mp hρ_bot
  have hle6 : Nat.card A ≤ Nat.card (Equiv.Perm (A ⧸ ψ.range)) :=
    Nat.card_le_card_of_injective ρ hρ_inj
  have hperm6 : Nat.card (Equiv.Perm (A ⧸ ψ.range)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
    change Nat.factorial ψ.range.index = 6
    rw [hr_idx]; decide
  have hA360 : Nat.card A = 360 := halt360
  omega

private lemma le_normalizer_of_card_sq {G : Type} [Group G] [Finite G]
    (p : ℕ) (hp : p.Prime) (P : Subgroup G) (hP : Nat.card P = p ^ 2)
    (I : Subgroup G) (hIP : I ≤ P) :
    P ≤ Subgroup.normalizer (I : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcomm : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    have hxy : (⟨x, hx⟩ : P) * ⟨y, hIP hy⟩ = ⟨y, hIP hy⟩ * ⟨x, hx⟩ := hcomm.is_comm.comm _ _
    have hval : x * y = y * x := congrArg Subtype.val hxy
    rwa [hval, mul_assoc, mul_inv_cancel, mul_one]
  · intro hxy
    have hcomm' : (⟨x, hx⟩ : P) * ⟨x * y * x⁻¹, hIP hxy⟩ = ⟨x * y * x⁻¹, hIP hxy⟩ * ⟨x, hx⟩ :=
      hcomm.is_comm.comm _ _
    have hval : x * (x * y * x⁻¹) = (x * y * x⁻¹) * x := congrArg Subtype.val hcomm'
    have hxy_eq : x * y * x⁻¹ = y := by
      have h1 : x * (x * y * x⁻¹) = x * y := by
        simpa [mul_assoc] using hval
      exact mul_left_cancel h1
    rwa [← hxy_eq]

private lemma not_simple_144 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (h144 : Nat.card G = 144) : False := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨hd3, hm3, hg3, hf3, hP3⟩ := sylow_facts hnc 3 2 (by decide) (by omega)
    (by rw [h144]; decide) (by rw [h144]; decide) (by rw [h144]; omega)
  have hP3' : ∀ P : Sylow 3 G, Nat.card (P : Subgroup G) = 9 := fun P => by simpa using hP3 P
  rw [h144] at hd3 hf3
  have hn3 : Nat.card (Sylow 3 G) = 16 := by
    have hle16 : Nat.card (Sylow 3 G) ≤ 16 := Nat.le_of_dvd (by decide) hd3
    interval_cases h : Nat.card (Sylow 3 G) <;> simp_all
    all_goals exact absurd hf3 (by decide)
  obtain ⟨_, _, hg2, _, hP2⟩ := sylow_facts hnc 2 4 (by decide) (by omega)
    (by rw [h144]; decide) (by rw [h144]; decide) (by rw [h144]; omega)
  have hP2' : ∀ P : Sylow 2 G, Nat.card (P : Subgroup G) = 16 := fun P => by simpa using hP2 P
  by_cases htriv : ∀ P Q : Sylow 3 G, P ≠ Q → ((P : Subgroup G) ⊓ (Q : Subgroup G)) = ⊥
  · let _ : Fintype (Sylow 3 G) := Fintype.ofFinite _
    let _ : Fintype (Sylow 2 G) := Fintype.ofFinite _
    have : Nontrivial (Sylow 2 G) := by
      rw [Nat.card_eq_fintype_card] at hg2
      exact Fintype.one_lt_card_iff_nontrivial.mp hg2
    obtain ⟨Q1, Q2, hQne⟩ := exists_pair_ne (Sylow 2 G)
    let A := Σ P : Sylow 3 G, {x : (P : Subgroup G) // x.1 ≠ 1}
    let f : A → G := fun px => px.2.1.1
    have hf_inj : Function.Injective f := by
      rintro ⟨P, ⟨x, hxP⟩, hxne⟩ ⟨Q, ⟨y, hyQ⟩, hyne⟩ hxy
      dsimp only [f] at hxy; subst hxy
      have hPQ : P = Q := by
        by_contra hne
        have hxI : x ∈ ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) := ⟨hxP, hyQ⟩
        rw [htriv P Q hne, Subgroup.mem_bot] at hxI
        exact hxne hxI
      subst hPQ; rfl
    let S3 := Finset.univ.image f
    have hS3_card : S3.card = 128 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sigma]
      have hfib : ∀ P : Sylow 3 G, Fintype.card {x : (P : Subgroup G) // x.1 ≠ 1} = 8 := by
        intro P
        have hP : Fintype.card (P : Subgroup G) = 9 := by
          rw [← Nat.card_eq_fintype_card]; exact hP3' P
        have heq := Fintype.card_subtype_compl (fun x : (P : Subgroup G) => x = 1)
        have hsub : Fintype.card {x : (P : Subgroup G) // x.1 ≠ 1} =
            Fintype.card {x : (P : Subgroup G) // x ≠ 1} :=
          Fintype.card_congr (Equiv.subtypeEquivRight (fun x =>
          ⟨fun h heq => h (congrArg Subtype.val heq), fun h heq => h (Subtype.ext heq)⟩))
        have h1 : Fintype.card {x : (P : Subgroup G) // x = 1} = 1 := Fintype.card_unique
        rw [hsub, heq, hP, h1]
      rw [Finset.sum_congr rfl (fun P _ => hfib P), Finset.sum_const, Finset.card_univ, smul_eq_mul,
        ← Nat.card_eq_fintype_card, hn3]
    let S2 := Finset.univ.filter (fun x : G => x ∈ (Q1 : Subgroup G) ∨ x ∈ (Q2 : Subgroup G))
    have hS2_card := card_two_sylow_union 2 4 (by decide) (by omega) Q1 Q2 hQne (hP2 Q1) (hP2 Q2)
    have hdisj : Disjoint S3 S2 := by
      rw [Finset.disjoint_left]
      intro x hx3 hx2
      obtain ⟨⟨P, ⟨y, hyP⟩, hyne⟩, _, rfl⟩ := Finset.mem_image.mp hx3
      have hd9 : orderOf y ∣ 9 := by
        have h := orderOf_dvd_natCard (⟨y, hyP⟩ : (P : Subgroup G))
        rw [hP3' P, Subgroup.orderOf_mk] at h; exact h
      have hd16 : orderOf y ∣ 16 := by
        rcases (Finset.mem_filter.mp hx2).2 with hy1 | hy2
        · have h := orderOf_dvd_natCard (⟨y, hy1⟩ : (Q1 : Subgroup G))
          rw [hP2' Q1, Subgroup.orderOf_mk] at h; exact h
        · have h := orderOf_dvd_natCard (⟨y, hy2⟩ : (Q2 : Subgroup G))
          rw [hP2' Q2, Subgroup.orderOf_mk] at h; exact h
      have h1 : orderOf y = 1 := Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 9 16) hd9 hd16
      exact hyne (orderOf_eq_one_iff.mp h1)
    have hle144 : (S3 ∪ S2).card ≤ 144 := by
      have h := Finset.card_le_univ (S3 ∪ S2)
      rw [← Nat.card_eq_fintype_card, h144] at h; exact h
    rw [Finset.card_union_of_disjoint hdisj, hS3_card] at hle144
    have h24 : 24 ≤ S2.card := hS2_card
    omega
  · push Not at htriv
    obtain ⟨P, Q, hPQ, hne_bot⟩ := htriv
    let I : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G)
    have hI_lt : Nat.card I < 9 := by
      rw [← hP3' P]; exact card_inf_lt_of_ne_sylow hPQ (by rw [hP3' P, hP3' Q])
    have hI_gt1 : 1 < Nat.card I := by
      have hpos : 0 < Nat.card I := Nat.card_pos
      have hne1 : Nat.card I ≠ 1 := fun h1 => hne_bot (Subgroup.card_eq_one.mp h1)
      omega
    have hI_dvd : Nat.card I ∣ 9 := by
      rw [← hP3' P]; exact Subgroup.card_dvd_of_le inf_le_left
    have hI3 : Nat.card I = 3 := by
      interval_cases h : Nat.card I <;> simp_all
    let N : Subgroup G := Subgroup.normalizer (I : Set G)
    have hPN : (P : Subgroup G) ≤ N := le_normalizer_of_card_sq 3 (by decide) P (hP3 P) I inf_le_left
    have hQN : (Q : Subgroup G) ≤ N := le_normalizer_of_card_sq 3 (by decide) Q (hP3 Q) I inf_le_right
    have h9dvdN : 9 ∣ Nat.card N := by
      rw [← hP3' P]; exact Subgroup.card_dvd_of_le hPN
    have hN_gt9 : 9 < Nat.card N := by
      have hU := card_two_sylow_union 3 2 (by decide) (by omega) P Q hPQ (hP3 P) (hP3 Q)
      have hsub : (Finset.univ.filter (fun x : G => x ∈ (P : Subgroup G) ∨ x ∈ (Q : Subgroup G))).card ≤
          Nat.card N := by
        rw [← card_filter_subgroup N]
        exact Finset.card_le_card (fun x hx => by
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases hx.2 with hxP | hxQ
          · exact hPN hxP
          · exact hQN hxQ)
      omega
    have hN_ne144 : Nat.card N ≠ 144 := by
      intro hN144
      have hNtop : N = ⊤ := Subgroup.eq_top_of_card_eq N (by rw [hN144, h144])
      have hInorm : I.Normal := by
        rw [← Subgroup.normalizer_eq_top_iff]; exact hNtop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal I hInorm with hb | ht
      · exact hne_bot hb
      · have h1 : Nat.card I = 144 := by rw [ht, Subgroup.card_top, h144]
        omega
    have hN_ne_top : N ≠ ⊤ := fun ht => hN_ne144 (by rw [ht, Subgroup.card_top, h144])
    have hfactN := two_mul_card_dvd_index_fact hnc N hN_ne_top
    rw [h144] at hfactN
    have hNmul : N.index * Nat.card N = 144 := by
      rw [Subgroup.index_mul_card, h144]
    have hidx_gt4 : 4 < N.index := by
      by_contra hle4
      have hfdvd : Nat.factorial N.index ∣ Nat.factorial 4 :=
        Nat.factorial_dvd_factorial (by omega)
      exact absurd (hfactN.trans hfdvd) (by decide)
    obtain ⟨m, hm⟩ := h9dvdN
    have hm16 : N.index * m = 16 := by
      have h1 : 9 * (N.index * m) = 144 := by rw [← hNmul, hm]; ring
      omega
    have hm_gt1 : 1 < m := by omega
    have hN18 : Nat.card N = 18 := by
      have hlt4 : m < 4 := by
        by_contra hge
        have h20 : 5 * 4 ≤ N.index * m := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hne3 : m ≠ 3 := by intro h3; rw [h3] at hm16; omega
      have hm2 : m = 2 := by omega
      omega
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let P' : Subgroup N := P.toSubgroup.subgroupOf N
    let Q' : Subgroup N := Q.toSubgroup.subgroupOf N
    have hP'card : Nat.card P' = 9 := by
      rw [← hP3' P]
      exact Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hPN x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hQ'card : Nat.card Q' = 9 := by
      rw [← hP3' Q]
      exact Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hQN x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let sP' : Sylow 3 N :=
      { toSubgroup := P'
        isPGroup' := IsPGroup.of_card (n := 2) (by simpa using hP'card)
        is_maximal' := by
          intro R hR hle
          have hR_le : Nat.card R ≤ 9 := by
            obtain ⟨t, ht⟩ := hR.exists_card_eq
            have hd : 3 ^ t ∣ 18 := by rw [← ht, ← hN18]; exact Subgroup.card_subgroup_dvd_card R
            have ht2 : t ≤ 2 := by
              by_contra hgt
              have h27 : 27 ∣ 3 ^ t := pow_dvd_pow 3 (by omega : 3 ≤ t)
              exact absurd (h27.trans hd) (by decide)
            rw [ht]; exact Nat.pow_le_pow_right (by decide) ht2
          exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hP'card]; exact hR_le)).symm }
    let sQ' : Sylow 3 N :=
      { toSubgroup := Q'
        isPGroup' := IsPGroup.of_card (n := 2) (by simpa using hQ'card)
        is_maximal' := by
          intro R hR hle
          have hR_le : Nat.card R ≤ 9 := by
            obtain ⟨t, ht⟩ := hR.exists_card_eq
            have hd : 3 ^ t ∣ 18 := by rw [← ht, ← hN18]; exact Subgroup.card_subgroup_dvd_card R
            have ht2 : t ≤ 2 := by
              by_contra hgt
              have h27 : 27 ∣ 3 ^ t := pow_dvd_pow 3 (by omega : 3 ≤ t)
              exact absurd (h27.trans hd) (by decide)
            rw [ht]; exact Nat.pow_le_pow_right (by decide) ht2
          exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hQ'card]; exact hR_le)).symm }
    have hidxP' : (sP' : Subgroup N).index = 2 := by
      have h := Subgroup.index_mul_card (sP' : Subgroup N)
      change sP'.index * Nat.card P' = Nat.card N at h
      rw [hP'card, hN18] at h; omega
    have hdvd2 : Nat.card (Sylow 3 N) ∣ 2 := by
      rw [← hidxP']; exact Sylow.card_dvd_index sP'
    have hmod3 : Nat.card (Sylow 3 N) % 3 = 1 := by
      have hm := card_sylow_modEq_one 3 N
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by decide : 1 < 3)] at hm
      exact hm
    have hs1 : Nat.card (Sylow 3 N) = 1 := by
      have hle2 : Nat.card (Sylow 3 N) ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
      omega
    let _ : Fintype (Sylow 3 N) := Fintype.ofFinite _
    have _ : Subsingleton (Sylow 3 N) := by
      rw [Nat.card_eq_fintype_card] at hs1
      exact Fintype.card_le_one_iff_subsingleton.mp hs1.le
    have heq' : sP' = sQ' := Subsingleton.elim sP' sQ'
    apply hPQ
    apply Sylow.ext
    ext x
    constructor
    · intro hx
      have hx' : (⟨x, hPN hx⟩ : N) ∈ (sP' : Subgroup N) := hx
      rw [heq'] at hx'
      exact hx'
    · intro hx
      have hx' : (⟨x, hQN hx⟩ : N) ∈ (sQ' : Subgroup N) := hx
      rw [← heq'] at hx'
      exact hx'

private lemma iso_A5_of_card_60 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hnc : ¬ IsMulCommutative G) (h60 : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨hd5, hm5, hg5, _, hP5⟩ := sylow_facts hnc 5 1 (by decide) (by omega)
    (by rw [h60]; decide) (by rw [h60]; decide) (by rw [h60]; omega)
  rw [h60] at hd5
  have hn5 : Nat.card (Sylow 5 G) = 6 := by
    have hle12 : Nat.card (Sylow 5 G) ≤ 12 := Nat.le_of_dvd (by decide) hd5
    interval_cases h : Nat.card (Sylow 5 G) <;> simp_all
  obtain ⟨hd2, hm2, hg2, hf2, hP2⟩ := sylow_facts hnc 2 2 (by decide) (by omega)
    (by rw [h60]; decide) (by rw [h60]; decide) (by rw [h60]; omega)
  have hP2' : ∀ P : Sylow 2 G, Nat.card (P : Subgroup G) = 4 := fun P => by simpa using hP2 P
  rw [h60] at hd2 hf2
  have hn2 : Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
    have hle15 : Nat.card (Sylow 2 G) ≤ 15 := Nat.le_of_dvd (by decide) hd2
    interval_cases h : Nat.card (Sylow 2 G) <;> simp_all
    all_goals exact absurd hf2 (by decide)
  rcases hn2 with hn2_5 | hn2_15
  · have : Fact (Nat.Prime 2) := ⟨by decide⟩
    obtain ⟨P0⟩ := (inferInstance : Nonempty (Sylow 2 G))
    have hidx5 : (Subgroup.normalizer (P0 : Set G)).index = 5 := by
      rw [← Sylow.card_eq_index_normalizer P0, hn2_5]
    exact iso_A5_of_index_five hnc h60 (Subgroup.normalizer (P0 : Set G)) hidx5
  · by_cases htriv : ∀ P Q : Sylow 2 G, P ≠ Q → ((P : Subgroup G) ⊓ (Q : Subgroup G)) = ⊥
    · exfalso
      let _ : Fintype (Sylow 2 G) := Fintype.ofFinite _
      let A := Σ P : Sylow 2 G, {x : (P : Subgroup G) // x.1 ≠ 1}
      let f : A → G := fun px => px.2.1.1
      have hf_inj : Function.Injective f := by
        rintro ⟨P, ⟨x, hxP⟩, hxne⟩ ⟨Q, ⟨y, hyQ⟩, hyne⟩ hxy
        dsimp only [f] at hxy; subst hxy
        have hPQ : P = Q := by
          by_contra hne
          have hxI : x ∈ ((P : Subgroup G) ⊓ (Q : Subgroup G) : Subgroup G) := ⟨hxP, hyQ⟩
          rw [htriv P Q hne, Subgroup.mem_bot] at hxI
          exact hxne hxI
        subst hPQ; rfl
      let S2 := Finset.univ.image f
      have hS2_card : S2.card = 45 := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sigma]
        have hfib : ∀ P : Sylow 2 G, Fintype.card {x : (P : Subgroup G) // x.1 ≠ 1} = 3 := by
          intro P
          have hP : Fintype.card (P : Subgroup G) = 4 := by
            rw [← Nat.card_eq_fintype_card]; exact hP2' P
          have heq := Fintype.card_subtype_compl (fun x : (P : Subgroup G) => x = 1)
          have hsub : Fintype.card {x : (P : Subgroup G) // x.1 ≠ 1} =
              Fintype.card {x : (P : Subgroup G) // x ≠ 1} :=
            Fintype.card_congr (Equiv.subtypeEquivRight (fun x =>
          ⟨fun h heq => h (congrArg Subtype.val heq), fun h heq => h (Subtype.ext heq)⟩))
          have h1 : Fintype.card {x : (P : Subgroup G) // x = 1} = 1 := Fintype.card_unique
          rw [hsub, heq, hP, h1]
        rw [Finset.sum_congr rfl (fun P _ => hfib P), Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Nat.card_eq_fintype_card, hn2_15]
      let S5 := Finset.univ.filter (fun x : G => orderOf x = 5)
      have hS5_card := card_order_prime_ge (G := G) 5 (by decide) (by simpa using hP5)
      rw [hn5] at hS5_card
      have hdisj : Disjoint S2 S5 := by
        rw [Finset.disjoint_left]
        intro x hx2 hx5
        obtain ⟨⟨P, ⟨y, hyP⟩, hyne⟩, _, rfl⟩ := Finset.mem_image.mp hx2
        have hd4 : orderOf y ∣ 4 := by
          have h := orderOf_dvd_natCard (⟨y, hyP⟩ : (P : Subgroup G))
          rw [hP2' P, Subgroup.orderOf_mk] at h; exact h
        have ho5 : orderOf y = 5 := (Finset.mem_filter.mp hx5).2
        rw [ho5] at hd4
        exact absurd hd4 (by decide)
      have hle60 : (S2 ∪ S5).card ≤ 60 := by
        have h := Finset.card_le_univ (S2 ∪ S5)
        rw [← Nat.card_eq_fintype_card, h60] at h; exact h
      rw [Finset.card_union_of_disjoint hdisj, hS2_card] at hle60
      have h24 : 24 ≤ S5.card := hS5_card
      omega
    · push Not at htriv
      obtain ⟨P, Q, hPQ, hne_bot⟩ := htriv
      let I : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G)
      have hI_lt : Nat.card I < 4 := by
        rw [← hP2' P]; exact card_inf_lt_of_ne_sylow hPQ (by rw [hP2' P, hP2' Q])
      have hI_gt1 : 1 < Nat.card I := by
        have hpos : 0 < Nat.card I := Nat.card_pos
        have hne1 : Nat.card I ≠ 1 := fun h1 => hne_bot (Subgroup.card_eq_one.mp h1)
        omega
      have hI_dvd : Nat.card I ∣ 4 := by
        rw [← hP2' P]; exact Subgroup.card_dvd_of_le inf_le_left
      have hI2 : Nat.card I = 2 := by
        interval_cases h : Nat.card I <;> simp_all
      let N : Subgroup G := Subgroup.normalizer (I : Set G)
      have hPN : (P : Subgroup G) ≤ N := le_normalizer_of_card_sq 2 (by decide) P (hP2 P) I inf_le_left
      have hQN : (Q : Subgroup G) ≤ N := le_normalizer_of_card_sq 2 (by decide) Q (hP2 Q) I inf_le_right
      have h4dvdN : 4 ∣ Nat.card N := by
        rw [← hP2' P]; exact Subgroup.card_dvd_of_le hPN
      have hN_gt4 : 4 < Nat.card N := by
        have hU := card_two_sylow_union 2 2 (by decide) (by omega) P Q hPQ (hP2 P) (hP2 Q)
        have hsub : (Finset.univ.filter (fun x : G => x ∈ (P : Subgroup G) ∨ x ∈ (Q : Subgroup G))).card ≤
            Nat.card N := by
          rw [← card_filter_subgroup N]
          exact Finset.card_le_card (fun x hx => by
            rw [Finset.mem_filter] at hx ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases hx.2 with hxP | hxQ
            · exact hPN hxP
            · exact hQN hxQ)
        omega
      have hN_ne60 : Nat.card N ≠ 60 := by
        intro hN60
        have hNtop : N = ⊤ := Subgroup.eq_top_of_card_eq N (by rw [hN60, h60])
        have hInorm : I.Normal := by
          rw [← Subgroup.normalizer_eq_top_iff]; exact hNtop
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal I hInorm with hb | ht
        · exact hne_bot hb
        · have h1 : Nat.card I = 60 := by rw [ht, Subgroup.card_top, h60]
          omega
      have hN_ne_top : N ≠ ⊤ := fun ht => hN_ne60 (by rw [ht, Subgroup.card_top, h60])
      have hfactN := two_mul_card_dvd_index_fact hnc N hN_ne_top
      rw [h60] at hfactN
      have hNmul : N.index * Nat.card N = 60 := by
        rw [Subgroup.index_mul_card, h60]
      have hidx_gt4 : 4 < N.index := by
        by_contra hle4
        have hfdvd : Nat.factorial N.index ∣ Nat.factorial 4 :=
          Nat.factorial_dvd_factorial (by omega)
        exact absurd (hfactN.trans hfdvd) (by decide)
      obtain ⟨m, hm⟩ := h4dvdN
      have hm15 : N.index * m = 15 := by
        have h1 : 4 * (N.index * m) = 60 := by rw [← hNmul, hm]; ring
        omega
      have hm_gt1 : 1 < m := by omega
      have hN_idx5 : N.index = 5 := by
        have hlt4 : m < 4 := by
          by_contra hge
          have h20 : 5 * 4 ≤ N.index * m := Nat.mul_le_mul (by omega) (by omega)
          omega
        have hne2 : m ≠ 2 := by intro h2; rw [h2] at hm15; omega
        have hm3 : m = 3 := by omega
        rw [hm3] at hm15; omega
      exact iso_A5_of_index_five hnc h60 N hN_idx5

private lemma classify_even_le_150 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hle : Nat.card G ≤ 150) (heven : Even (Nat.card G))
    (hnp2 : ∀ k : ℕ, Nat.card G ≠ 2 ^ k) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hgt2 : 2 < Nat.card G := by
    have hne1 : Nat.card G ≠ 1 := fun h => hnp2 0 (by simpa using h)
    have hne2 : Nat.card G ≠ 2 := fun h => hnp2 1 (by simpa using h)
    omega
  rcases even_le_150_cases (Nat.card G) hle heven hnp2 hpos with
    hm4 | h56 | h60 | h120 | h132 | h144 | hm1
  · exact absurd (not_simple_of_two_exactly_divides hm4 hgt2) id
  · exact absurd (not_simple_56 hnc h56) id
  · exact iso_A5_of_card_60 hnc h60
  · exact absurd (not_simple_120 hnc h120) id
  · exact absurd (not_simple_132 hnc h132) id
  · exact absurd (not_simple_144 hnc h144) id
  · rcases hm1 with ⟨p, k, hp, hk, hdvd, hndvd, hlt, huniq⟩
    obtain ⟨hsdvd, hsmod, hsgt1, hsfact, _⟩ := sylow_facts hnc p k hp hk hdvd hndvd hlt
    have hs1 := huniq _ hsdvd hsmod hsfact
    omega

end EvenSimple150

theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro s hle heven hnp2 G₁ G₂ G₃ _ _ _ _ _ _ _ _ _ hs1 hs2 hs3 hnc1 hnc2 hnc3
  obtain ⟨e1⟩ := EvenSimple150.classify_even_le_150 (G := G₁)
    (hs1 ▸ hle) (hs1 ▸ heven) (hs1 ▸ hnp2) hnc1
  obtain ⟨e2⟩ := EvenSimple150.classify_even_le_150 (G := G₂)
    (hs2 ▸ hle) (hs2 ▸ heven) (hs2 ▸ hnp2) hnc2
  exact Or.inl ⟨e1.trans e2.symm⟩
