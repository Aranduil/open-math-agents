import OMAReductions.R_arxiv_2008_00573_R3
import Mathlib

-- Credit: @bigdegenenergy
-- Reduces R3.H1 (odd Euler characteristic) to four steps, proving H1, H2, and H3:
-- H1 lifts any witness across even loop-padding increments via Hall matching;
-- H2 solves all single-vertex (and by duality single-face) degree sequences;
-- H3 solves the dense regime 5 * (n + m) <= e and the large-degree regime (>= 7 away from one mark);
-- H4 is strictly easier than R3.H1: it restricts to 2 <= n <= m, explicit finite edge bound
-- n + m < e < 5 * (n + m) at fixed (n, m), low degrees present, and Hall-padding-irreducible inputs.

namespace OMA.R_arxiv_2008_00573_R3_H1_R1

open OMA.S_arxiv_2008_00573 Finset

def H1 : Prop :=
  ∀ (n m : ℕ),
    let W := fun (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) =>
      ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
        Function.Involutive p ∧ Function.Involutive q ∧
        (∀ x, p x ≠ x ∧ q x ≠ x ∧ p (q x) = q (p x) ∧ p (q x) ≠ x) ∧
        (∀ x, v (p x) = v x ∧ f (q x) = f x) ∧
        (∀ i, (univ.filter fun x => v x = i).card = 2 * d i) ∧
        (∀ j, (univ.filter fun x => f x = j).card = 2 * t j) ∧
        (∀ c : Fin n × Fin m, Even (univ.filter fun x => (v x, f x) = c).card) ∧
        (∀ u : Flag e → Bool, (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
          ((∀ x, u (p x) = u x) → ∀ x y, v x = v y → u x = u y) ∧
          ((∀ x, u (q x) = u x) → ∀ x y, f x = f y → u x = u y)) ∧
        (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
          (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y)
    ∀ (k e : ℕ) (a d : Fin n → ℕ) (b t : Fin m → ℕ),
      (∑ i, a i) = 2 * k → (∑ j, b j) = 2 * k →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e →
      (∀ i, a i ≤ d i ∧ Even (d i - a i)) →
      (∀ j, b j ≤ t j ∧ Even (t j - b j)) →
      (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
        (∑ i ∈ I, a i) ≤ (∑ j ∈ J, b j) →
        (∑ i ∈ I, d i) + (∑ j ∈ J, b j) ≤ (∑ j ∈ J, t j) + (∑ i ∈ I, a i)) →
      W k a b → W e d t

def H2 : Prop :=
  ∀ (e m : ℕ), 0 < m →
    ∀ (d : Fin 1 → ℕ) (t : Fin m → ℕ), (∀ i, 0 < d i) → (∀ j, 0 < t j) →
    (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → 1 + m < e → Odd (1 + m + e) →
    ∃ (p q : Flag e → Flag e) (v : Flag e → Fin 1) (f : Flag e → Fin m),
      Function.Involutive p ∧ Function.Involutive q ∧
      (∀ x, p x ≠ x ∧ q x ≠ x ∧ p (q x) = q (p x) ∧ p (q x) ≠ x) ∧
      (∀ x, v (p x) = v x ∧ f (q x) = f x) ∧
      (∀ i, (univ.filter fun x => v x = i).card = 2 * d i) ∧
      (∀ j, (univ.filter fun x => f x = j).card = 2 * t j) ∧
      (∀ c : Fin 1 × Fin m, Even (univ.filter fun x => (v x, f x) = c).card) ∧
      (∀ u : Flag e → Bool, (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
        ((∀ x, u (p x) = u x) → ∀ x y, v x = v y → u x = u y) ∧
        ((∀ x, u (q x) = u x) → ∀ x y, f x = f y → u x = u y)) ∧
      (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
        (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y)

def H3 : Prop :=
  ∀ (e n m : ℕ), 2 ≤ n → n ≤ m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ), (∀ i, 0 < d i) → (∀ j, 0 < t j) →
    (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m < e → Odd (n + m + e) →
    (5 * (n + m) ≤ e ∨ (∃ x y, 4 ≤ d x + t y ∧ (∀ i, i ≠ x → 7 ≤ d i) ∧ ∀ j, j ≠ y → 7 ≤ t j)) →
    ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
      Function.Involutive p ∧ Function.Involutive q ∧
      (∀ x, p x ≠ x ∧ q x ≠ x ∧ p (q x) = q (p x) ∧ p (q x) ≠ x) ∧
      (∀ x, v (p x) = v x ∧ f (q x) = f x) ∧
      (∀ i, (univ.filter fun x => v x = i).card = 2 * d i) ∧
      (∀ j, (univ.filter fun x => f x = j).card = 2 * t j) ∧
      (∀ c : Fin n × Fin m, Even (univ.filter fun x => (v x, f x) = c).card) ∧
      (∀ u : Flag e → Bool, (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
        ((∀ x, u (p x) = u x) → ∀ x y, v x = v y → u x = u y) ∧
        ((∀ x, u (q x) = u x) → ∀ x y, f x = f y → u x = u y)) ∧
      (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
        (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y)

-- Open core: 2 <= n <= m, explicit linear edge bound n + m < e < 5 * (n + m) (finitely many
-- degree profiles at each fixed n and m), multiple low-degree labels (< 7), and minimal under
-- Hall loop-padding.
def H4 : Prop :=
  ∀ (e n m : ℕ), 2 ≤ n → n ≤ m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ), (∀ i, 0 < d i) → (∀ j, 0 < t j) →
    (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m < e → e < 5 * (n + m) → Odd (n + m + e) →
    ¬ (∃ x y, 4 ≤ d x + t y ∧ (∀ i, i ≠ x → 7 ≤ d i) ∧ ∀ j, j ≠ y → 7 ≤ t j) →
    (∀ (k : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ), k < e → n + m < k → Odd (n + m + k) →
      (∑ i, a i) = 2 * k → (∑ j, b j) = 2 * k →
      (∀ i, 0 < a i ∧ a i ≤ d i ∧ Even (d i - a i)) →
      (∀ j, 0 < b j ∧ b j ≤ t j ∧ Even (t j - b j)) →
      (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
        (∑ i ∈ I, a i) ≤ (∑ j ∈ J, b j) →
        (∑ i ∈ I, d i) + (∑ j ∈ J, b j) ≤ (∑ j ∈ J, t j) + (∑ i ∈ I, a i)) → False) →
    ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
      Function.Involutive p ∧ Function.Involutive q ∧
      (∀ x, p x ≠ x ∧ q x ≠ x ∧ p (q x) = q (p x) ∧ p (q x) ≠ x) ∧
      (∀ x, v (p x) = v x ∧ f (q x) = f x) ∧
      (∀ i, (univ.filter fun x => v x = i).card = 2 * d i) ∧
      (∀ j, (univ.filter fun x => f x = j).card = 2 * t j) ∧
      (∀ c : Fin n × Fin m, Even (univ.filter fun x => (v x, f x) = c).card) ∧
      (∀ u : Flag e → Bool, (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
        ((∀ x, u (p x) = u x) → ∀ x y, v x = v y → u x = u y) ∧
        ((∀ x, u (q x) = u x) → ∀ x y, f x = f y → u x = u y)) ∧
      (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
        (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y)

theorem ncard_label {A L : Type} [Fintype A] [DecidableEq L] (g : A → L) (y : L) :
    {x | g x = y}.ncard = (univ.filter (fun x => g x = y)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

theorem extend_even {x y z : ℕ} (h₁ : y ≤ x ∧ Even (x - y))
    (h₂ : z ≤ y ∧ Even (y - z)) : z ≤ x ∧ Even (x - z) := by
  refine ⟨h₂.1.trans h₁.1, ?_⟩
  have heq : x - z = (x - y) + (y - z) := by omega
  rw [heq]
  exact h₁.2.add h₂.2

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_R3.H1 := by
  classical
  intro lift one dense core
  have ordered :
    ∀ (e n m : ℕ), 0 < n → 0 < m → n ≤ m →
      ∀ (d : Fin n → ℕ) (t : Fin m → ℕ), (∀ i, 0 < d i) → (∀ j, 0 < t j) →
        (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m < e → Odd (n + m + e) →
        ∃ (p q : Flag e → Flag e) (v : Flag e → Fin n) (f : Flag e → Fin m),
          Function.Involutive p ∧ Function.Involutive q ∧
          (∀ x, p x ≠ x) ∧ (∀ x, q x ≠ x) ∧
          (∀ x, p (q x) = q (p x)) ∧ (∀ x, p (q x) ≠ x) ∧
          (∀ x, v (p x) = v x) ∧ (∀ x, f (q x) = f x) ∧
          (∀ i, {x | v x = i}.ncard = 2 * d i) ∧
          (∀ j, {x | f x = j}.ncard = 2 * t j) ∧
          (∀ a, Even (univ.filter fun x => (v x, f x) = (v a, f a)).card) ∧
          (∀ u : Flag e → Bool, (∀ x, u (p x) = u x) →
            (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
            ∀ x y, v x = v y → u x = u y) ∧
          (∀ u : Flag e → Bool, (∀ x, u (q x) = u x) →
            (∀ x y, (v x, f x) = (v y, f y) → u x = u y) →
            ∀ x y, f x = f y → u x = u y) ∧
          (∀ u : Flag e → Bool, (∀ x y, v x = v y → u x = u y) →
            (∀ x y, f x = f y → u x = u y) → ∀ x y, u x = u y) := by
    intro e n m hn hm hnm d t hd ht ds ts hgt ho
    by_cases hn1 : n = 1
    · subst hn1
      obtain ⟨p, q, v, f, hi, hj, hmov, hlab, hv, hf, he, hl, hg⟩ :=
        one e m hm d t hd ht ds ts hgt ho
      exact ⟨p, q, v, f, hi, hj, fun x => (hmov x).1, fun x => (hmov x).2.1,
        fun x => (hmov x).2.2.1, fun x => (hmov x).2.2.2, fun x => (hlab x).1,
        fun x => (hlab x).2, fun i => (ncard_label v i).trans (hv i),
        fun j => (ncard_label f j).trans (hf j), fun x => he (v x, f x),
        fun u hu hc => (hl u hc).1 hu, fun u hu hc => (hl u hc).2 hu, hg⟩
    have hn2 : 2 ≤ n := by omega
    let C (k : ℕ) := ∃ (a : Fin n → ℕ) (b : Fin m → ℕ), n + m < k ∧
      Odd (n + m + k) ∧ (∑ i, a i) = 2 * k ∧ (∑ j, b j) = 2 * k ∧
      (∀ i, 0 < a i ∧ a i ≤ d i ∧ Even (d i - a i)) ∧
      (∀ j, 0 < b j ∧ b j ≤ t j ∧ Even (t j - b j)) ∧
      (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
        (∑ i ∈ I, a i) ≤ (∑ j ∈ J, b j) →
        (∑ i ∈ I, d i) + (∑ j ∈ J, b j) ≤ (∑ j ∈ J, t j) + (∑ i ∈ I, a i))
    have hC : ∃ k, C k := ⟨e, d, t, hgt, ho, ds, ts,
      fun i => ⟨hd i, le_rfl, by simp⟩, fun j => ⟨ht j, le_rfl, by simp⟩,
      fun _ _ _ => by omega⟩
    obtain ⟨a, b, hkg, hkp, has, hbs, ha, hb, hab⟩ := Nat.find_spec hC
    have hmin :
      (∀ (k : ℕ) (a' : Fin n → ℕ) (b' : Fin m → ℕ), k < Nat.find hC → n + m < k →
        Odd (n + m + k) → (∑ i, a' i) = 2 * k → (∑ j, b' j) = 2 * k →
        (∀ i, 0 < a' i ∧ a' i ≤ a i ∧ Even (a i - a' i)) →
        (∀ j, 0 < b' j ∧ b' j ≤ b j ∧ Even (b j - b' j)) →
        (∀ (I : Finset (Fin n)) (J : Finset (Fin m)),
          (∑ i ∈ I, a' i) ≤ (∑ j ∈ J, b' j) →
          (∑ i ∈ I, a i) + (∑ j ∈ J, b' j) ≤ (∑ j ∈ J, b j) + (∑ i ∈ I, a' i)) → False) := by
      intro l a' b' hlt hlg hlp has' hbs' ha' hb' hab'
      have hrel i := extend_even (ha i).2 (ha' i).2
      have hrel' j := extend_even (hb j).2 (hb' j).2
      have hl : C l := ⟨a', b', hlg, hlp, has', hbs',
        fun i => ⟨(ha' i).1, (hrel i).1, (hrel i).2⟩,
        fun j => ⟨(hb' j).1, (hrel' j).1, (hrel' j).2⟩, ?_⟩
      · exact (not_lt_of_ge (Nat.find_min' hC hl)) hlt
      · intro I J hs
        have h₁ := hab' I J hs
        have h₂ := hab I J (by omega)
        omega
    obtain ⟨p, q, v, f, hi, hj, hmov, hlab, hv, hf, he, hl, hg⟩ :=
      lift n m (Nat.find hC) e a d b t has hbs ds ts
        (fun i => (ha i).2) (fun j => (hb j).2) hab (by
          by_cases hbig : 5 * (n + m) ≤ Nat.find hC ∨
              (∃ x y, 4 ≤ a x + b y ∧ (∀ i, i ≠ x → 7 ≤ a i) ∧ ∀ j, j ≠ y → 7 ≤ b j)
          · exact dense (Nat.find hC) n m hn2 hnm a b
              (fun i => (ha i).1) (fun j => (hb j).1) has hbs hkg hkp hbig
          · rw [not_or] at hbig
            exact core (Nat.find hC) n m hn2 hnm a b
              (fun i => (ha i).1) (fun j => (hb j).1) has hbs hkg (lt_of_not_ge hbig.1) hkp hbig.2 hmin)
    exact ⟨p, q, v, f, hi, hj, fun x => (hmov x).1, fun x => (hmov x).2.1,
      fun x => (hmov x).2.2.1, fun x => (hmov x).2.2.2, fun x => (hlab x).1,
      fun x => (hlab x).2, fun i => (ncard_label v i).trans (hv i),
      fun j => (ncard_label f j).trans (hf j), fun x => he (v x, f x),
      fun u hu hc => (hl u hc).1 hu, fun u hu hc => (hl u hc).2 hu, hg⟩
  intro e n m hn hm d t hd ht sd st bound ho
  have hlt : n + m < e := by
    obtain ⟨r, hr⟩ := ho
    omega
  rcases le_total n m with hnm | hmn
  · exact ordered e n m hn hm hnm d t hd ht sd st hlt ho
  obtain ⟨p, q, v, f, hp, hq, fp, fq, c, r, vp, fq', dv, tf, ev, lv, lf, g⟩ :=
    ordered e m n hm hn hmn t d ht hd st sd (by omega) (by rwa [Nat.add_comm m n])
  refine ⟨q, p, f, v, hq, hp, fq, fp, fun x => (c x).symm, ?_, fq', vp, tf, dv, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← c x]
    exact r x
  · intro a
    have eq : (univ.filter fun x => (f x, v x) = (f a, v a)) =
        (univ.filter fun x => (v x, f x) = (v a, f a)) := by
      ext x
      simp only [mem_filter, Prod.mk.injEq, and_comm]
    rw [eq]
    exact ev a
  · intro u hu he
    exact lf u hu fun x y hxy => he x y (congrArg Prod.swap hxy)
  · intro u hu he
    exact lv u hu fun x y hxy => he x y (congrArg Prod.swap hxy)
  · exact fun u hf hv => g u hv hf

end OMA.R_arxiv_2008_00573_R3_H1_R1
