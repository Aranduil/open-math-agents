import OMAStatements.S_mo_385740
import Mathlib

/-!
# MO 385740: n - 2 determined labels suffice for reconstruction

AI-assisted (Claude). Credit @timlantin.
Source: https://mathoverflow.net/questions/385740

Proof sketch. Only two vertices are unlabeled and the deck bijection sigma
permutes them, fixing every labeled vertex. We show sigma itself is the
required isomorphism. Labeled-labeled edges are read off the card of an
unlabeled vertex; labeled-unlabeled edges off the card of the other
unlabeled vertex (its card isomorphism must send the surviving unlabeled
vertex to the surviving unlabeled vertex); the edge between the two
unlabeled vertices off the card of a labeled vertex, which exists as n >= 3.
-/

namespace OMA.P385740

theorem card_adj {n : ℕ} (G H : SimpleGraph (Fin n)) (v v' : Fin n)
    (e : G.induce {x : Fin n | x ≠ v} ≃g H.induce {x : Fin n | x ≠ v'})
    (x y : Fin n) (hx : x ≠ v) (hy : y ≠ v) :
    G.Adj x y ↔ H.Adj (e ⟨x, hx⟩).val (e ⟨y, hy⟩).val :=
  (e.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)).symm

theorem unl {n k : ℕ} (G H : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n)
    (hσ : ∀ v : Fin n, v.val < k → σ v = v) (v : Fin n)
    (e : G.induce {x : Fin n | x ≠ v} ≃g H.induce {x : Fin n | x ≠ σ v})
    (he : ∀ x : {x : Fin n // x ≠ v}, x.val.val < k → (e x).val = x.val)
    (x : Fin n) (hx : x ≠ v) (hxk : ¬ x.val < k) :
    ¬ (e ⟨x, hx⟩).val.val < k := by
  intro h
  have htσ : (e ⟨x, hx⟩).val ≠ σ v := (e ⟨x, hx⟩).property
  have htv : (e ⟨x, hx⟩).val ≠ v := by
    intro h'
    apply htσ
    rw [h']
    exact (hσ v (h' ▸ h)).symm
  have h1 : (e ⟨(e ⟨x, hx⟩).val, htv⟩).val = (e ⟨x, hx⟩).val := he ⟨_, htv⟩ h
  have h2 : e ⟨(e ⟨x, hx⟩).val, htv⟩ = e ⟨x, hx⟩ := Subtype.ext h1
  have h3 := e.injective h2
  have h4 : (e ⟨x, hx⟩).val = x := congrArg Subtype.val h3
  exact hxk (h4 ▸ h)

theorem key {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n)
    (hσ : ∀ v : Fin n, v.val < n - 2 → σ v = v)
    (hc : ∀ v : Fin n, ∃ e : G.induce {x : Fin n | x ≠ v} ≃g H.induce {x : Fin n | x ≠ σ v},
      ∀ x : {x : Fin n // x ≠ v}, x.val.val < n - 2 → (e x).val = x.val)
    (x y : Fin n) : G.Adj x y ↔ H.Adj (σ x) (σ y) := by
  have ne_of : ∀ a b : Fin n, a.val ≠ b.val → a ≠ b := fun a b h h' => h (congrArg _ h')
  have val_ne : ∀ a b : Fin n, a ≠ b → a.val ≠ b.val := fun a b h h' => h (Fin.ext h')
  have σunl : ∀ a : Fin n, ¬ a.val < n - 2 → ¬ (σ a).val < n - 2 := by
    intro a ha h
    have h1 := hσ (σ a) h
    have h2 := σ.injective h1
    exact ha (h2 ▸ h)
  have LU : ∀ x y : Fin n, x.val < n - 2 → ¬ y.val < n - 2 →
      (G.Adj x y ↔ H.Adj (σ x) (σ y)) := by
    intro x y hx hy
    have hz : ∃ z : Fin n, ¬ z.val < n - 2 ∧ z.val ≠ y.val := by
      by_cases h : y.val = n - 2
      · exact ⟨⟨n - 1, by omega⟩, by simp only []; omega, by simp only []; omega⟩
      · exact ⟨⟨n - 2, by omega⟩, by simp only []; omega, by simp only []; omega⟩
    obtain ⟨z, hz, hzy⟩ := hz
    obtain ⟨e, he⟩ := hc z
    have hxz : x ≠ z := ne_of _ _ (by omega)
    have hyz : y ≠ z := ne_of _ _ (by omega)
    have h1 : (e ⟨x, hxz⟩).val = x := he ⟨x, hxz⟩ hx
    have A := unl G H σ hσ z e he y hyz hy
    have B := val_ne _ _ (e ⟨y, hyz⟩).property
    have C := σunl y hy
    have D := val_ne _ _ (fun h : σ y = σ z => hyz (σ.injective h))
    have E := σunl z hz
    have h2 : (e ⟨y, hyz⟩).val = σ y := by
      apply Fin.ext
      have := (e ⟨y, hyz⟩).val.isLt
      have := (σ y).isLt
      have := (σ z).isLt
      omega
    rw [card_adj G H z (σ z) e x y hxz hyz, h1, h2, hσ x hx]
  by_cases hxy : x = y
  · subst hxy
    simp
  by_cases hx : x.val < n - 2
  · by_cases hy : y.val < n - 2
    · obtain ⟨e, he⟩ := hc ⟨n - 2, by omega⟩
      have hxu : x ≠ ⟨n - 2, by omega⟩ := ne_of _ _ (by simp only []; omega)
      have hyu : y ≠ ⟨n - 2, by omega⟩ := ne_of _ _ (by simp only []; omega)
      have h1 : (e ⟨x, hxu⟩).val = x := he ⟨x, hxu⟩ hx
      have h2 : (e ⟨y, hyu⟩).val = y := he ⟨y, hyu⟩ hy
      rw [card_adj G H _ _ e x y hxu hyu, h1, h2, hσ x hx, hσ y hy]
    · exact LU x y hx hy
  · by_cases hy : y.val < n - 2
    · rw [G.adj_comm, H.adj_comm]
      exact LU y x hy hx
    · have h0 : σ ⟨0, by omega⟩ = (⟨0, by omega⟩ : Fin n) := hσ _ (by simp only []; omega)
      obtain ⟨e, he⟩ := hc ⟨0, by omega⟩
      have hx0 : x ≠ ⟨0, by omega⟩ := ne_of _ _ (by simp only []; omega)
      have hy0 : y ≠ ⟨0, by omega⟩ := ne_of _ _ (by simp only []; omega)
      have A := unl G H σ hσ _ e he x hx0 hx
      have B := unl G H σ hσ _ e he y hy0 hy
      have C := σunl x hx
      have D := σunl y hy
      have E := val_ne _ _ (fun h : σ x = σ y => hxy (σ.injective h))
      have F : (e ⟨x, hx0⟩).val.val ≠ (e ⟨y, hy0⟩).val.val := by
        intro h
        have h1 : e ⟨x, hx0⟩ = e ⟨y, hy0⟩ := Subtype.ext (Fin.ext h)
        exact hxy (congrArg Subtype.val (e.injective h1))
      have h1 := (e ⟨x, hx0⟩).val.isLt
      have h2 := (e ⟨y, hy0⟩).val.isLt
      have h3 := (σ x).isLt
      have h4 := (σ y).isLt
      rw [card_adj G H _ _ e x y hx0 hy0]
      by_cases hc1 : (e ⟨x, hx0⟩).val.val = (σ x).val
      · have e1 : (e ⟨x, hx0⟩).val = σ x := Fin.ext hc1
        have e2 : (e ⟨y, hy0⟩).val = σ y := Fin.ext (by omega)
        rw [e1, e2]
      · have e1 : (e ⟨x, hx0⟩).val = σ y := Fin.ext (by omega)
        have e2 : (e ⟨y, hy0⟩).val = σ x := Fin.ext (by omega)
        rw [e1, e2, H.adj_comm]

end OMA.P385740

theorem OMA.solution : type_of% @OMA.S_mo_385740.main := by
  intro n hn G H hd
  obtain ⟨σ, hσ, hc⟩ := hd
  exact ⟨⟨σ, fun {a b} => (OMA.P385740.key hn G H σ hσ hc a b).symm⟩, hσ⟩
