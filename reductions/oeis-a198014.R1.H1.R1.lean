import OMAReductions.R_oeis_a198014_R1

-- Reduction oeis-a198014.R1.H1.R1 of step oeis-a198014.R1.H1
-- Credit: @dywsy21
/-!
A site is a run of outer edges between consecutive vertices of degree three.
Site zero contains the root. Subdivision at one rim pentagon turns its face
into a hexagon and splits a side. We keep the ordering of the other sites.
Two local patch operations suffice, subdivision and removal of a single
hexagon along three or four edges. Iterating the latter detaches a strip
and reduces the flat case to two hexagons sharing an edge. We construct
and prove uniqueness of this base map below.
Subdivision gives the five one-pentagon inequalities and the four-side
strip recurrence, including its corrections at the endpoints.

For the original triangle, at a fixed occupied site the possible later
occupied sites form an interval. Only its endpoints can occur together.
Counting by the last occupied site gives
  3 m(n) = 2 n (n+1)^2 + [n = 1 mod 3].
The identification of m(n) with the identity fixed count works directly
with the chosen representative and the subgroup closure in the parent.

The marked-map construction and the subdivision operation follow @GusEllerm.
The one-pentagon inequalities and the strip interpretation are discussed by
@Mapika at https://github.com/Mapika/open-math-agents/blob/e7c1ac894f93590970977ef5fb1615cc351afaf7/research/three-pentagon-nanocones/exact.md
-/
namespace OMA.R_oeis_a198014_R1_H1_R1
open OMA.S_oeis_a198014 PowerSeries
open scoped Pointwise

/-- Subdivision of a rim edge and its inverse, contraction of the inserted
degree-two vertex. The distinguished rim face changes size only at site p.
The single-site correspondences in the source are _z272 and _z209. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
def H1 : Prop :=
  let J (s : List ℕ) :=
    let w := (s.map side).flatten
    Quot (fun P Q : {M : MapData //
      ((∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6))
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let cut (s : List ℕ) (p : ℕ) :=
    (s.foldr (fun a (t : List ℕ × (ℕ → List ℕ)) =>
      (a :: t.1, fun i => if i < a then i :: (a-i) :: t.1 else a :: t.2 (i-a)))
      ([], fun _ => [])).2 p
  let rim (s : List ℕ) (x : J s) (p : ℕ) :=
    let w := (s.map side).flatten
    let pos := 0 :: (List.range w.length).filter fun i => w[i]?.getD 0 == 3
    let M := x.out.val
    (orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root))).card = 5
  ∀ s p, 3 ≤ s.length → s.length ≤ 5 → p < s.sum →
    ∃ e : {x : J s // rim s x p} ≃ {y : J (cut s p) // ¬rim (cut s p) y p},
      ∀ x q, q < s.sum → q ≠ p → (rim (cut s p) (e x).1 q ↔ rim s x.1 q)

/-- Remove one hexagon. The exposed arc is 3, k twos, 3 for k equal to 2 or
3, with the initial 3 written at the end of the cyclic word. The new root
is the vertex at the other end of that arc. The untouched portion v has
no consecutive threes, so it cannot share the opposite edge. In the
three-edge case the subsequent sites on the same side are preserved. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
def H2 : Prop :=
  let W (w : List ℕ) :=
    Quot (fun P Q : {M : MapData //
      ((∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6))
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let E (w : List ℕ) (x : W w) (p : ℕ) :=
    let pos := 0 :: (List.range w.length).filter fun i => w[i]?.getD 0 == 3
    let M := x.out.val
    (orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root))).card = 5
  ∀ (k t : ℕ) (s : List ℕ), (k = 2 ∨ k = 3) → 6 ≤ k+s.length → k+s.length ≤ 8 →
    let v := (List.replicate t [2,3]).flatten ++ (s.map side).flatten
    let u := List.replicate k 2 ++ [3] ++ v ++ [3]
    let w := 2 :: (v ++ 2 :: List.replicate (4-k) 3)
    ∃ e : {x : W u // ¬E u x 0} ≃ W w,
      k = 2 → ∀ x q, q ≤ t → (E w (e x) q ↔ E u x.val (q+1))

section MapComm
variable {α β : Type*}
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma send_pow (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) : ∀ n : ℕ, ∀ d, e ((r ^ n) d) = (s ^ n) (e d) := by
  intro n
  induction n with
  | zero => intro d; simp
  | succ n ih =>
    intro d
    rw [pow_succ', Equiv.Perm.mul_apply, h, ih, pow_succ', Equiv.Perm.mul_apply]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma send_inv (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (d : α) : e (r⁻¹ d) = s⁻¹ (e d) := by
  apply s.injective
  rw [← h, Equiv.Perm.coe_inv, Equiv.Perm.coe_inv, r.apply_symm_apply, s.apply_symm_apply]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma send_zpow (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (n : ℤ) (d : α) : e ((r ^ n) d) = (s ^ n) (e d) := by
  cases n with
  | ofNat m =>
    simpa using send_pow e r s h m d
  | negSucc m =>
    simp only [zpow_negSucc]
    have hinv : ∀ x, e (r⁻¹ x) = s⁻¹ (e x) := send_inv e r s h
    simpa [inv_pow] using send_pow e r⁻¹ s⁻¹ hinv (m + 1) d
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma send_cycle (e : α ≃ β) (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : ∀ d, e (r d) = s (e d)) (x y : α) :
    r.SameCycle x y ↔ s.SameCycle (e x) (e y) := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, (send_zpow e r s h n x).symm⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, e.injective ?_⟩
    rw [send_zpow e r s h n x, hn]
end MapComm
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma patch_equivalence (word : List ℕ) :
    Equivalence (fun P Q : {M : MapData // IsPatch word M} => Isomorphic P.val Q.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P
    exact ⟨Equiv.refl _, fun _ => rfl, Or.inl ⟨fun _ => rfl, Equiv.Perm.SameCycle.rfl⟩⟩
  · rintro ⟨M, hM⟩ ⟨N, hN⟩ ⟨h, hf, hbranch⟩
    have hMflip : ∀ d, M.flip (M.flip d) = d := fun d => (hM.1 d).1
    have hNflip : ∀ d, N.flip (N.flip d) = d := fun d => (hN.1 d).1
    have hMflip_inv : M.flip⁻¹ = M.flip := by
      apply inv_eq_of_mul_eq_one_right; ext d; simp [Equiv.Perm.mul_apply, hMflip]
    have hfsym : ∀ d, h.symm (N.flip d) = M.flip (h.symm d) := by
      intro d; apply h.injective; rw [h.apply_symm_apply, hf, h.apply_symm_apply]
    refine ⟨h.symm, hfsym, ?_⟩
    rcases hbranch with ⟨ht, hsc⟩ | ⟨ht, hsc⟩
    · left
      have htsym : ∀ d, h.symm (N.turn d) = M.turn (h.symm d) := by
        intro d; apply h.injective; rw [h.apply_symm_apply, ht, h.apply_symm_apply]
      have hfc : ∀ d, h.symm (face N d) = face M (h.symm d) := by
        intro d; simp [face, Equiv.Perm.mul_apply, hfsym, htsym]
      refine ⟨htsym, ?_⟩
      have h1 := (send_cycle h.symm (face N) (face M) hfc (h M.root) N.root).mp hsc
      simpa using h1.symm
    · right
      have htsym : ∀ d, h.symm (N.turn d) = M.turn.symm (h.symm d) := by
        intro d
        apply h.injective
        rw [h.apply_symm_apply]
        have := ht (M.turn.symm (h.symm d))
        simpa using (N.turn.symm.injective (by simpa [Equiv.Perm.coe_inv] using this.symm)).symm
      have hfc_rev : ∀ d, M.flip (h.symm (face N d)) = (face M)⁻¹ (M.flip (h.symm d)) := by
        intro d
        change M.flip (h.symm (N.turn (N.flip d))) = (M.turn * M.flip)⁻¹ (M.flip (h.symm d))
        rw [htsym, hfsym, mul_inv_rev, hMflip_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
      refine ⟨htsym, ?_⟩
      let e := h.symm.trans M.flip
      have hec : ∀ d, e (face N d) = (face M)⁻¹ (e d) := hfc_rev
      have h1 := (send_cycle e (face N) (face M)⁻¹ hec (N.flip (h M.root)) N.root).mp hsc
      have heval : e (N.flip (h M.root)) = M.root := by
        simp [e, hfsym, hMflip]
      rw [heval, Equiv.Perm.sameCycle_inv] at h1
      exact h1.symm
  · rintro ⟨M, hM⟩ ⟨N, hN⟩ ⟨K, hK⟩ ⟨h1, hf1, hb1⟩ ⟨h2, hf2, hb2⟩
    have hKflip : ∀ d, K.flip (K.flip d) = d := fun d => (hK.1 d).1
    have hKflip_inv : K.flip⁻¹ = K.flip := by
      apply inv_eq_of_mul_eq_one_right; ext d; simp [Equiv.Perm.mul_apply, hKflip]
    refine ⟨h1.trans h2, fun d => by simp [hf1, hf2], ?_⟩
    rcases hb1 with ⟨ht1, hsc1⟩ | ⟨ht1, hsc1⟩ <;> rcases hb2 with ⟨ht2, hsc2⟩ | ⟨ht2, hsc2⟩
    · left
      refine ⟨fun d => by simp [ht1, ht2], ?_⟩
      have hfc2 : ∀ d, h2 (face N d) = face K (h2 d) := by
        intro d; simp [face, Equiv.Perm.mul_apply, hf2, ht2]
      have h1' := (send_cycle h2 (face N) (face K) hfc2 (h1 M.root) N.root).mp hsc1
      exact h1'.trans hsc2
    · right
      refine ⟨fun d => by simp [ht1, ht2], ?_⟩
      let e := h2.trans K.flip
      have hec : ∀ d, e (face N d) = (face K)⁻¹ (e d) := by
        intro d
        change K.flip (h2 (N.turn (N.flip d))) = (K.turn * K.flip)⁻¹ (K.flip (h2 d))
        rw [ht2, hf2, mul_inv_rev, hKflip_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
      have h1' := (send_cycle e (face N) (face K)⁻¹ hec (h1 M.root) N.root).mp hsc1
      rw [Equiv.Perm.sameCycle_inv] at h1'
      exact h1'.trans hsc2
    · right
      refine ⟨fun d => ?_, ?_⟩
      · simp only [Equiv.trans_apply, ht1]
        have := send_inv h2 N.turn K.turn ht2 (h1 d)
        simpa [Equiv.Perm.coe_inv] using this
      · have hfc2 : ∀ d, h2 (face N d) = face K (h2 d) := by
          intro d; simp [face, Equiv.Perm.mul_apply, hf2, ht2]
        have h1' := (send_cycle h2 (face N) (face K) hfc2 (N.flip (h1 M.root)) N.root).mp hsc1
        rw [hf2] at h1'
        exact h1'.trans hsc2
    · left
      refine ⟨fun d => ?_, ?_⟩
      · simp only [Equiv.trans_apply, ht1]
        have hinv : ∀ x, h2 (N.turn.symm x) = K.turn (h2 x) := by
          intro x
          have hx := ht2 (N.turn.symm x)
          have := congrArg K.turn hx
          simpa using this.symm
        exact hinv (h1 d)
      · let e := h2.trans K.flip
        have hec : ∀ d, e (face N d) = (face K)⁻¹ (e d) := by
          intro d
          change K.flip (h2 (N.turn (N.flip d))) = (K.turn * K.flip)⁻¹ (K.flip (h2 d))
          rw [ht2, hf2, mul_inv_rev, hKflip_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv]
        have h1' := (send_cycle e (face N) (face K)⁻¹ hec (N.flip (h1 M.root)) N.root).mp hsc1
        rw [Equiv.Perm.sameCycle_inv] at h1'
        have heval : e (N.flip (h1 M.root)) = h2 (h1 M.root) := by
          simp [e, hf2, hKflip]
        rw [heval] at h1'
        exact h1'.trans hsc2
section OrbitFacts
variable {k l : ℕ}
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
@[simp] lemma mem_orbit {r : Equiv.Perm (Fin k)} {d x : (Fin k)} :
    x ∈ orbit r d ↔ r.SameCycle d x := by
  classical simp [orbit]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma orbit_self (r : Equiv.Perm (Fin k)) (d : (Fin k)) : d ∈ orbit r d := by
  simp [Equiv.Perm.SameCycle.rfl]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma orbit_mem (r : Equiv.Perm (Fin k)) (d : (Fin k)) : orbit r d ∈ orbits r := by
  classical exact Finset.mem_image_of_mem _ (Finset.mem_univ d)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma orbit_eq {r : Equiv.Perm (Fin k)} {d e : (Fin k)} (h : r.SameCycle d e) :
    orbit r d = orbit r e := by
  ext x
  simp only [mem_orbit]
  exact ⟨h.symm.trans, h.trans⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma orbit_apply (r : Equiv.Perm (Fin k)) (d : (Fin k)) : orbit r (r d) = orbit r d := by
  ext x
  simp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma orbit_inv (r : Equiv.Perm (Fin k)) (d : (Fin k)) : orbit r⁻¹ d = orbit r d := by
  ext x
  simp
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma orbits_inv (r : Equiv.Perm (Fin k)) : orbits r⁻¹ = orbits r := by
  classical
  ext s
  simp [orbits, orbit_inv]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma cycle_on (r : Equiv.Perm (Fin k)) (d : (Fin k)) :
    r.IsCycleOn (orbit r d : Set (Fin k)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_coe, mem_orbit] at hx ⊢
    simpa using hx
  · intro x _ y _ hxy
    exact r.injective hxy
  · intro y hy
    simp only [Finset.mem_coe, mem_orbit] at hy
    refine ⟨r⁻¹ y, ?_, by simp⟩
    simp only [Finset.mem_coe, mem_orbit]
    simpa [Equiv.Perm.coe_inv] using hy
  · intro x hx y hy
    simp only [Finset.mem_coe, mem_orbit] at hx hy
    exact hx.symm.trans hy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma pow_card (r : Equiv.Perm (Fin k)) (d : (Fin k)) :
    (r ^ (orbit r d).card) d = d :=
  (cycle_on r d).pow_card_apply (orbit_self r d)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma powers_eq (r : Equiv.Perm (Fin k)) (d : (Fin k)) {m n : ℕ} :
    (r ^ m) d = (r ^ n) d ↔ m ≡ n [MOD (orbit r d).card] :=
  (cycle_on r d).pow_apply_eq_pow_apply (orbit_self r d)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma pow_exists (r : Equiv.Perm (Fin k)) {d e : (Fin k)} (h : r.SameCycle d e) :
    ∃ n < (orbit r d).card, (r ^ n) d = e :=
  (cycle_on r d).exists_pow_eq (orbit_self r d) (mem_orbit.mpr h)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma send_orbit (e : (Fin k) ≃ (Fin l)) (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l))
    (h : ∀ d, e (r d) = s (e d)) (d : (Fin k)) :
    (orbit r d).map e.toEmbedding = orbit s (e d) := by
  ext y
  simp only [Finset.mem_map, mem_orbit, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (send_cycle e r s h d x).mp hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    exact (send_cycle e r s h d (e.symm y)).mpr (by simpa using hy)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma send_card (e : (Fin k) ≃ (Fin l)) (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l))
    (h : ∀ d, e (r d) = s (e d)) (d : (Fin k)) :
    (orbit r d).card = (orbit s (e d)).card := by
  rw [← send_orbit e r s h d, Finset.card_map]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma send_orbits_card (e : (Fin k) ≃ (Fin l)) (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l))
    (h : ∀ d, e (r d) = s (e d)) :
    (orbits r).card = (orbits s).card := by
  classical
  have himg : (orbits r).image (fun O => O.map e.toEmbedding) = orbits s := by
    ext T
    simp only [Finset.mem_image, orbits, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨e d, (send_orbit e r s h d).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨orbit r (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
      rw [send_orbit e r s h (e.symm y), e.apply_symm_apply]
  rw [← himg]
  symm
  apply Finset.card_image_of_injective
  intro A B hAB
  ext x
  have hx := Finset.ext_iff.mp hAB (e x)
  simpa using hx
end OrbitFacts

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma side_len (s : ℕ) : (side s).length = 2 * s + 1 := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.length_cons,
      List.length_append, List.length_nil] at ih ⊢
    omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma side_threes (s : ℕ) : (side s).count 3 = s := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.count_cons,
      List.count_append, List.count_nil, beq_self_eq_true, Nat.reduceBEq,
      ite_true, Bool.false_eq_true, ite_false] at ih ⊢
    omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
private lemma side_succ (a : ℕ) : side (a + 1) = side a ++ [2, 3] := by
  simp only [side, List.replicate_succ', List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.cons_append]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
private lemma side_pattern (a j : ℕ) (hj : j < (side a).length) :
    (side a)[j] = 3 ↔ j % 2 = 0 ∧ 2 ≤ j := by
  induction a generalizing j with
  | zero =>
    have hj0 : j = 0 := by simp [side_len] at hj; omega
    subst hj0; simp [side]
  | succ a ih =>
    rw [side_len] at hj
    by_cases hlt : j < (side a).length
    · have hget : (side (a + 1))[j]'(by rw [side_len]; omega) = (side a)[j] := by
        simp only [side_succ]; exact List.getElem_append_left hlt
      rw [hget]; exact ih j hlt
    · rw [side_len] at hlt
      have hget : (side (a + 1))[j]'(by rw [side_len]; omega) =
          ([2, 3] : List ℕ)[j - (2 * a + 1)]'(by simp; omega) := by
        simp only [side_succ]
        rw [List.getElem_append_right (by rw [side_len]; omega)]
        congr 1; rw [side_len]
      rw [hget]
      have hcases : j = 2 * a + 1 ∨ j = 2 * a + 2 := by omega
      rcases hcases with rfl | rfl
      · have : 2 * a + 1 - (2 * a + 1) = 0 := by omega
        simp only [this, List.getElem_cons_zero]; omega
      · have : 2 * a + 2 - (2 * a + 1) = 1 := by omega
        simp only [this, List.getElem_cons_succ, List.getElem_cons_zero, true_iff]; omega
lemma word_len (n : ℕ) : (boundary n).length = 6*n+7 := by
  simp [boundary, side_len]
  omega

lemma word_pattern (n i : ℕ) (hi : i < (boundary n).length) :
    (boundary n)[i] = 3 ↔
      (2 ≤ i ∧ i ≤ 2*n ∧ i%2 = 0) ∨ (2*n+3 ≤ i ∧ i ≤ 4*n+3 ∧ i%2 = 1) ∨
      (4*n+6 ≤ i ∧ i ≤ 6*n+6 ∧ i%2 = 0) := by
  have hL := word_len n
  unfold boundary at hi hL ⊢
  by_cases h : i < (side n ++ side (n+1)).length
  · rw [List.getElem_append_left h]
    simp only [List.length_append, side_len] at h
    by_cases h' : i < (side n).length
    · rw [List.getElem_append_left h', side_pattern]
      rw [side_len] at h'; omega
    · rw [List.getElem_append_right (le_of_not_gt h'), side_pattern]
      rw [side_len] at h' ⊢
      omega
  · rw [List.getElem_append_right (le_of_not_gt h), side_pattern]
    simp only [List.length_append, side_len] at h ⊢
    omega

lemma word_symmetry (n i : ℕ) (hi : i < 6*n+7) :
    let j := (2*n+1+(6*n+7)+1-i) % (6*n+7)
    (boundary n)[j]'(by rw [word_len]; exact Nat.mod_lt _ (by omega)) = 3 ↔
    (boundary n)[i]'(by rw [word_len]; exact hi) = 3 := by
  intro j
  rw [word_pattern, word_pattern]
  by_cases h : i ≤ 2*n+2
  · have hj : j = 2*n+2-i := by
      dsimp only [j]
      rw [show 2*n+1+(6*n+7)+1-i = 2*n+2-i+(6*n+7) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hj : j = 8*n+9-i := by
      dsimp only [j]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    omega

lemma word_degree {M : MapData} {w : List ℕ} {d : Fin M.size}
    (hw : boundaryWord M d = w) (i : ℕ) (hi : i < w.length) :
    degree M ((face M ^ i) d) = w[i] := by
  subst w
  simp only [boundaryWord, List.getElem_map, List.getElem_range]

lemma outside_len {M : MapData} {n : ℕ} {d : Fin M.size}
    (hw : boundaryWord M d = boundary n) : (outside M).card = 6*n+7 := by
  simpa only [boundaryWord, List.length_map, List.length_range, word_len] using
    congrArg List.length hw

lemma tag_at {M : MapData} {n : ℕ} {d : Fin M.size}
    (hw : boundaryWord M d = boundary n) (i : ℕ) (hi : i < 6*n+7) :
    degree M ((face M ^ i) d) = 3 ↔
      (2 ≤ i ∧ i ≤ 2*n ∧ i%2 = 0) ∨ (2*n+3 ≤ i ∧ i ≤ 4*n+3 ∧ i%2 = 1) ∨
      (4*n+6 ≤ i ∧ i ≤ 6*n+6 ∧ i%2 = 0) := by
  rw [word_degree hw i (by rw [word_len]; exact hi), word_pattern]

set_option maxHeartbeats 1000000 in
/-- The short side is the only one followed by another break-edge at
distance 2n+1. Thus an orientation-preserving map has no rerooting choice. -/
lemma unique_root {M : MapData} {n : ℕ} (hn : 0 < n)
    (hw : boundaryWord M M.root = boundary n)
    (d : Fin M.size) (hd : (face M).SameCycle M.root d)
    (hwd : boundaryWord M d = boundary n) : d = M.root := by
  obtain ⟨i, hi, rfl⟩ := pow_exists (face M) hd
  change i < (outside M).card at hi
  rw [outside_len hw] at hi
  have tr (j : ℕ) (hj : j < 6*n+7) (hij : i+j < 6*n+7) :
      (degree M ((face M ^ j) ((face M ^ i) M.root)) = 3) ↔
      (degree M ((face M ^ (i+j)) M.root) = 3) := by
    rw [Nat.add_comm i j, pow_add, Equiv.Perm.mul_apply]
  have h0 := tr 0 (by omega) (by omega)
  rw [tag_at hwd _ (by omega), tag_at hw _ (by omega)] at h0
  have hi' : i+1 < 6*n+7 := by omega
  have h1 := tr 1 (by omega) hi'
  rw [tag_at hwd _ (by omega), tag_at hw _ hi'] at h1
  have he : i = 0 ∨ i = 2*n+1 ∨ i = 4*n+4 := by omega
  have h2 := tr (2*n+1) (by omega) (by omega)
  have h3 := tr (2*n+2) (by omega) (by omega)
  rw [tag_at hwd _ (by omega), tag_at hw _ (by omega)] at h2 h3
  have : i = 0 := by omega
  simp [this]

lemma root_match {M N : MapData} {n : ℕ} (hn : 0 < n)
    (hw : boundaryWord M M.root = boundary n) (hw' : boundaryWord N N.root = boundary n)
    (e : Fin M.size ≃ Fin N.size) (hf : ∀ d, e (M.flip d) = N.flip (e d))
    (ht : ∀ d, e (M.turn d) = N.turn (e d)) (hr : (face N).SameCycle (e M.root) N.root) :
    e M.root = N.root := by
  have hfc : ∀ d, e (face M d) = face N (e d) := fun d => by simp [face, hf, ht]
  refine unique_root hn hw' _ hr.symm ?_
  rw [← hw]
  simp only [boundaryWord, outside_len hw, outside_len hw']
  refine List.map_congr_left fun j _ => ?_
  rw [← send_pow e _ _ hfc j M.root]
  exact (send_card e _ _ ht _).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma threes_length (w : List ℕ) :
    ((List.range w.length).filter fun j => w[j]?.getD 0 == 3).length = w.count 3 := by
  rw [← List.countP_eq_length_filter]
  induction w with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map]
    have hcomp : ((fun j => (a :: t)[j]?.getD 0 == 3) ∘ Nat.succ) =
        (fun j => t[j]?.getD 0 == 3) := by
      funext j
      simp
    rw [hcomp, ih, List.count_cons]
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma step_two {M : MapData} {w : List ℕ} (hM : IsPatch w M)
    (d : Fin M.size) (hd : degree M (face M d) = 2) :
    orbit (face M) (M.flip (face M d)) = orbit (face M) (M.flip d) := by
  have h := pow_card M.turn (face M d)
  change (M.turn ^ degree M (face M d)) (face M d) = _ at h
  rw [hd, pow_two, Equiv.Perm.mul_apply] at h
  have ht : M.turn (face M d) = M.flip d := M.turn.injective h
  have hface : face M (M.flip (face M d)) = M.flip d := by
    change M.turn (M.flip (M.flip (face M d))) = _
    rw [(hM.1 _).1, ht]
  exact (orbit_apply _ _).symm.trans (congrArg _ hface)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
set_option maxHeartbeats 500000 in
lemma site_cover {M : MapData} {n : ℕ} (hM : IsPatch (boundary n) M)
    (hw : boundaryWord M M.root = boundary n) :
    let w := boundary n
    let pos := 0 :: (List.range w.length).filter fun i => w[i]?.getD 0 == 3
    ∃ p, p < 3*n+2 ∧
      (orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root))).card = 5 := by
  intro w pos
  let J := (List.range w.length).filter fun i => w[i]?.getD 0 == 3
  have hlen : J.length = 3*n+2 := by
    rw [threes_length]
    simp only [w, boundary, List.count_append, side_threes]; omega
  have memJ (i : ℕ) (hi : i < 6*n+7) (h3 : degree M ((face M ^ i) M.root) = 3) : i ∈ J := by
    have hi' : i < w.length := by rw [word_len]; exact hi
    rw [word_degree hw _ hi'] at h3
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hi', by
      rw [List.getElem?_eq_getElem hi']; exact beq_iff_eq.mpr h3⟩
  have last : 6*n+6 ∈ J := memJ _ (by omega) ((tag_at hw _ (by omega)).mpr (by omega))
  have hp0 : (pos[0]?.getD 0) = 0 := rfl
  have thisSite (i : ℕ) (hi : i < 6*n+7) :
      ∃ p, p < 3*n+2 ∧ orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root)) =
          orbit (face M) (M.flip ((face M ^ i) M.root)) := by
    induction i with
    | zero => exact ⟨0, by omega, rfl⟩
    | succ i ih =>
      by_cases hlast : i+1 = 6*n+6
      · refine ⟨0, by omega, ?_⟩
        have hcy : face M ((face M ^ (i+1)) M.root) = M.root := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ',
            show i+1+1 = (orbit (face M) M.root).card from
              (by change _ = (outside M).card; rw [outside_len hw]; omega), pow_card]
        have hroot : degree M M.root = 2 := by
          have t := word_degree hw 0 (by rw [word_len]; omega)
          simpa [boundary, side] using t
        have he := step_two hM ((face M ^ (i+1)) M.root) (by rwa [hcy])
        rw [hcy] at he
        simpa only [hp0, pow_zero, Equiv.Perm.one_apply] using he
      rcases hM.2.2.2.2.2.2.2.2.1 ((face M ^ (i+1)) M.root) with h3 | ⟨h2,_⟩
      · obtain ⟨k,hk,hk'⟩ := List.getElem_of_mem (memJ (i+1) hi h3)
        obtain ⟨l,hl,hl'⟩ := List.getElem_of_mem last
        have hkl : k < l := by
          by_contra hbad
          rcases eq_or_lt_of_le (le_of_not_gt hbad) with rfl | hlt
          · omega
          · have hs : J.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
            have := List.pairwise_iff_getElem.mp hs l k hl hk hlt
            omega
        have eq : pos[k+1]?.getD 0 = i+1 := by
          change (0 :: J)[k+1]?.getD 0 = i+1
          rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hk, hk']; rfl
        exact ⟨k+1, by omega, by rw [eq]⟩
      · obtain ⟨p,hp,he⟩ := ih (by omega)
        have he' := step_two hM ((face M ^ i) M.root) (by
          rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact h2)
        rw [← Equiv.Perm.mul_apply (face M), ← pow_succ'] at he'
        exact ⟨p,hp,he.trans he'.symm⟩
  obtain ⟨d,hd,F,hF,h5,hfd⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.1
  have hfeq : F = orbit (face M) (M.flip d) := by
    rcases Finset.mem_image.mp (Finset.mem_erase.mp hF).2 with ⟨a,_,rfl⟩
    exact orbit_eq (mem_orbit.mp hfd)
  obtain ⟨i,hi,rfl⟩ := pow_exists (face M) (mem_orbit.mp hd)
  change i < (outside M).card at hi
  rw [outside_len hw] at hi
  obtain ⟨p,hp,he⟩ := thisSite i hi
  exact ⟨p,hp,by rw [he, ← hfeq, h5]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma across (M : MapData) (hM : ∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d)
    (d : Fin M.size) :
    let N : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip d⟩
    ∀ z, M.flip (face N z) = (face M)⁻¹ (M.flip z) := by
  intro N z
  have inv : M.flip⁻¹ = M.flip := by
    apply inv_eq_of_mul_eq_one_right
    apply Equiv.ext
    exact fun x => (hM x).1
  change M.flip (M.turn⁻¹ (M.flip z)) = (M.turn * M.flip)⁻¹ (M.flip z)
  rw [mul_inv_rev, inv, Equiv.Perm.mul_apply]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma across_out (M : MapData) (hM : ∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d)
    (d : Fin M.size) (hd : d ∈ outside M) :
    let N : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip d⟩
    (outside N).map M.flip.toEmbedding = outside M := by
  intro N
  have h := send_orbit M.flip (face N) (face M)⁻¹ (across M hM d) (M.flip d)
  rw [(hM d).1, orbit_inv] at h
  exact h.trans (orbit_eq (mem_orbit.mp hd).symm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
set_option maxHeartbeats 800000 in
lemma mirror_core {M : MapData} (d : Fin M.size) (hd : d ∈ outside M) (k : ℕ) :
  let A (k : ℕ) (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    ((inside M).filter (fun F => F.card = 5)).card + k = 6
  let rim (U : MapData) := ∃ z ∈ outside U, ∃ F ∈ inside U, F.card = 5 ∧ U.flip z ∈ F
  let N : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip d⟩
  A k M → A k N ∧ (rim M → rim N) := by
  classical
  intro A rim N hM
  have hf : ∀ z, M.flip (M.flip z) = z := fun z => (hM.1 z).1
  have hfc : ∀ z, M.flip (face N z) = (face M)⁻¹ (M.flip z) := across M hM.1 d
  have ho : (outside N).map M.flip.toEmbedding = outside M := across_out M hM.1 d hd
  have hm : ∀ z, z ∈ outside N ↔ M.flip z ∈ outside M := fun z => by
    rw [← ho]
    exact (Finset.mem_map' M.flip.toEmbedding).symm
  let v : Finset (Fin M.size) ↪ Finset (Fin M.size) :=
    ⟨Finset.map M.flip.toEmbedding, Finset.map_injective _⟩
  have horb : (orbits (face N)).map v = orbits (face M) := by
    ext F
    rw [Finset.mem_map, orbits, orbits]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨M.flip z, by
        change _ = (orbit (face N) z).map M.flip.toEmbedding
        rw [send_orbit _ _ _ hfc, orbit_inv]⟩
    · rintro ⟨z,rfl⟩
      refine ⟨orbit (face N) (M.flip z), ⟨_,rfl⟩, ?_⟩
      change (orbit (face N) (M.flip z)).map M.flip.toEmbedding = _
      rw [send_orbit _ _ _ hfc, orbit_inv, hf]
  have hin : (inside N).map v = inside M := by
    rw [inside, Finset.map_erase, horb, show v (outside N) = outside M from ho]; rfl
  have hturn (a b) : N.turn.SameCycle a b ↔ M.turn.SameCycle a b :=
    Equiv.Perm.sameCycle_inv
  have hadj (a b) : adjacent N a b ↔ adjacent M a b := or_congr (hturn a b) Iff.rfl
  have hav (a b c) : avoiding N a b c ↔ avoiding M a b c :=
    and_congr (not_congr (hturn a b)) (and_congr (not_congr (hturn a c)) (hadj b c))
  have hv : orbits N.turn = orbits M.turn := orbits_inv M.turn
  have hdeg (z) : degree N z = degree M z := congrArg Finset.card (orbit_inv M.turn z)
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := hM
  refine ⟨⟨h1, fun z h => h2 z ((hturn _ _).mp h),
    fun a b h g => h3 a b ((hturn _ _).mp h) ((hturn _ _).mp g), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b
    exact @Relation.ReflTransGen.mono _ (adjacent M) (adjacent N)
      (fun _ _ h => (hadj _ _).mpr h) a b (h4 a b)
  · rwa [hv]
  · intro z a b ha hb
    exact @Relation.ReflTransGen.mono _ (avoiding M z) (avoiding N z)
      (fun _ _ h => (hav z _ _).mpr h) a b
      (h6 z a b (fun h => ha ((hturn _ _).mpr h)) (fun h => hb ((hturn _ _).mpr h)))
  · rw [hv]
    rw [← horb, Finset.card_map] at h7
    exact h7
  · intro a b hab htab
    have hs := Equiv.Perm.sameCycle_inv.mp ((send_cycle M.flip _ _ hfc a b).mp hab)
    have hs' : (face M).SameCycle (M.turn a) (M.turn b) := by
      have h : (face M).SameCycle (face M (M.flip a)) (face M (M.flip b)) := by simpa using hs
      simpa only [face, Equiv.Perm.mul_apply, hf] using h
    exact M.turn.injective (h8 _ _ hs' (by simpa using (hturn _ _).mp htab))
  · intro z
    rw [hdeg]
    rcases h9 z with h | ⟨h2z,e,he,hze⟩
    · exact Or.inl h
    refine Or.inr ⟨h2z, M.flip ((face M)⁻¹ e), ?_, ?_⟩
    · rw [hm, hf]
      simpa [outside] using he
    · rw [hturn]
      have ht : M.turn (M.flip ((face M)⁻¹ e)) = e := (face M).apply_symm_apply e
      have hcy : M.turn.SameCycle (M.turn (M.flip ((face M)⁻¹ e))) (M.flip ((face M)⁻¹ e)) :=
        Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
      rw [ht] at hcy
      exact hze.trans hcy
  · intro F hF
    have hmem : v F ∈ inside M := by rw [← hin]; exact Finset.mem_map.mpr ⟨F,hF,rfl⟩
    simpa [v] using h10 _ hmem
  · rw [← hin, Finset.filter_map, Finset.card_map] at h11
    simpa [Function.comp_def, v] using h11
  · rintro ⟨z,hz,F,hF,h5,hzF⟩
    rw [← hin, Finset.mem_map] at hF
    obtain ⟨G,hG,rfl⟩ := hF
    refine ⟨M.flip z, by rwa [hm,hf], G,hG,by simpa [v] using h5,?_⟩
    change M.flip (M.flip z) ∈ G
    rw [hf]
    exact (Finset.mem_map' M.flip.toEmbedding).mp hzF

lemma mirror_patch {M : MapData} {w : List ℕ} (hM : IsPatch w M)
    (d : Fin M.size) (hd : d ∈ outside M) :
    let N : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip d⟩
    boundaryWord N N.root = w → IsPatch w N := by
  intro N hword
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,_⟩ := hM
  obtain ⟨⟨u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11⟩,rim⟩ :=
    mirror_core d hd 3 ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10, by omega⟩
  change ((inside N).filter (fun F => F.card = 5)).card + 3 = 6 at u11
  exact ⟨u1,u2,u3,u4,u5,u6,u7,u8,u9,u10, by omega, rim h12,N.root,orbit_self _ _, Or.inl hword⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma mirror_degree (M : MapData) (hM : ∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d)
    (k i : ℕ) (hi : i < (outside M).card) :
    let N : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip ((face M ^ k) M.root)⟩
    degree N ((face N ^ i) N.root) =
      degree M ((face M ^ ((k+(outside M).card+1-i) % (outside M).card)) M.root) := by
  intro N
  let L := (outside M).card
  have hf : ∀ z, M.flip (M.flip z) = z := fun z => (hM z).1
  have hc : ∀ z, M.flip (face N z) = (face M)⁻¹ (M.flip z) := across M hM _
  let z := ((face M)⁻¹ ^ i) ((face M ^ k) M.root)
  have hpow : (face N ^ i) N.root = M.flip z := by
    apply M.flip.injective
    rw [send_pow M.flip _ _ hc, hf z, show M.flip N.root = (face M ^ k) M.root from hf _]
  have hdeg : degree N (M.flip z) = degree M (face M z) := by
    change (orbit M.turn⁻¹ (M.flip z)).card = (orbit M.turn (M.turn (M.flip z))).card
    rw [orbit_inv, orbit_apply]
  have hz : face M z = (face M ^ ((k+L+1-i) % L)) M.root := by
    have h1 : face M z = (face M ^ (k+L+1-i)) M.root := by
      apply (face M ^ i).injective
      conv_rhs =>
        rw [← Equiv.Perm.mul_apply, ← pow_add,
          show i+(k+L+1-i) = (k+1)+(orbit (face M) M.root).card by
            change _ = _ + (outside M).card; unfold L; omega,
          pow_add, Equiv.Perm.mul_apply, pow_card]
      dsimp only [z]; rw [inv_pow]
      have hcomm : face M ^ i * face M = face M * face M ^ i :=
        (pow_succ (face M) i).symm.trans (pow_succ' (face M) i)
      rw [← Equiv.Perm.mul_apply (face M ^ i), hcomm, Equiv.Perm.mul_apply,
        ← Equiv.Perm.mul_apply (face M ^ i), mul_inv_cancel, Equiv.Perm.one_apply,
        ← Equiv.Perm.mul_apply, ← pow_succ']
    rw [h1, powers_eq]
    exact (Nat.mod_modEq _ L).symm
  rw [hpow, hdeg, hz]

set_option maxHeartbeats 600000 in
lemma mirror_word {M : MapData} {n : ℕ} (hM : IsPatch (boundary n) M)
    (k : ℕ) (hk : (boundaryWord M M.root = boundary n ∧ k = 2*n+1) ∨
           (boundaryWord M M.root = (boundary n).reverse ∧ k = 6*n+5)) :
    let N : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip ((face M ^ k) M.root)⟩
    boundaryWord N N.root = boundary n := by
  intro N
  have hlength : (outside M).card = 6*n+7 := by
    rcases hk with ⟨h,_⟩ | ⟨h,_⟩
    · exact outside_len h
    · simpa only [boundaryWord, List.length_map, List.length_range, List.length_reverse, word_len]
        using congrArg List.length h
  have hd : (face M ^ k) M.root ∈ outside M :=
    mem_orbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  have hl : (outside N).card = 6*n+7 := by
    have he : (outside N).map M.flip.toEmbedding = outside M := across_out M hM.1 _ hd
    rw [← he, Finset.card_map] at hlength
    exact hlength
  refine List.ext_getElem (by simp only [boundaryWord, List.length_map, List.length_range, hl,
    word_len]) fun i hi hw => ?_
  have hi' : i < 6*n+7 := by rwa [word_len] at hw
  simp only [boundaryWord, List.getElem_map, List.getElem_range]
  have hdeg : degree N ((face N ^ i) N.root) =
      degree M ((face M ^ ((k+(outside M).card+1-i) % (outside M).card)) M.root) :=
    mirror_degree M hM.1 _ _ (by omega)
  rw [hdeg, hlength]
  rcases hk with ⟨hwM,rfl⟩ | ⟨hwM,rfl⟩
  · let j := (2*n+1+(6*n+7)+1-i) % (6*n+7)
    have hj : j < (boundary n).length := by rw [word_len]; exact Nat.mod_lt _ (by omega)
    have hwj := word_degree hwM j hj
    have hwi := word_degree hwM i hw
    have h3 : (boundary n)[j] = 3 ↔ (boundary n)[i] = 3 := word_symmetry n i hi'
    rw [← hwj, ← hwi] at h3
    rw [← hwi]
    rcases hM.2.2.2.2.2.2.2.2.1 ((face M ^ i) M.root) with h | ⟨h,_⟩
    · exact (h3.mpr h).trans h.symm
    · rcases hM.2.2.2.2.2.2.2.2.1 ((face M ^ j) M.root) with h' | ⟨h',_⟩
      · have := h3.mp h'; omega
      · exact h'.trans h.symm
  · have hmod : (6*n+5+(6*n+7)+1-i) % (6*n+7) = 6*n+6-i := by
      rw [show 6*n+5+(6*n+7)+1-i = 6*n+6-i+(6*n+7) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod, word_degree hwM _ (by rw [List.length_reverse,word_len]; omega), List.getElem_reverse]
    congr 1
    rw [word_len]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma reroot {M : MapData} {w : List ℕ} (hM : IsPatch w M)
    (d : Fin M.size) (hd : d ∈ outside M) :
    let P := {M with root := d}
    outside P = outside M ∧ IsPatch w P ∧ boundaryWord P d = boundaryWord M d := by
  intro P
  have ho : outside P = outside M := orbit_eq (mem_orbit.mp hd).symm
  have hi : inside P = inside M := by rw [inside,ho]; rfl
  have hb : boundaryWord P = boundaryWord M := by
    funext z; rw [boundaryWord, boundaryWord, ho]; rfl
  refine ⟨ho, ?_, congrFun hb d⟩
  unfold IsPatch
  rw [ho,hi,hb]
  exact hM

lemma external_of_length {M : MapData} {w : List ℕ} (hM : IsPatch w M)
    (z : Fin M.size) (hz : 6 < (orbit (face M) z).card) :
    (face M).SameCycle z M.root := by
  by_contra bad
  have h : orbit (face M) z ∈ inside M := by
    refine Finset.mem_erase.mpr ⟨?_, orbit_mem _ _⟩
    intro eq
    have hm : M.root ∈ orbit (face M) z := by rw [eq]; exact orbit_self _ _
    exact bad (mem_orbit.mp hm)
  have := hM.2.2.2.2.2.2.2.2.2.1 _ h
  omega

lemma map_root {M N : MapData} {n : ℕ} (hn : 0 < n)
    (hw : boundaryWord M M.root = boundary n)
    (hN : IsPatch (boundary n) N) (hw' : boundaryWord N N.root = boundary n)
    (e : Fin M.size ≃ Fin N.size) (hf : ∀ d, e (M.flip d) = N.flip (e d))
    (ht : ∀ d, e (M.turn d) = N.turn (e d)) :
    e M.root = N.root := by
  have hc : ∀ d, e (face M d) = face N (e d) := fun d => by simp [face,hf,ht]
  apply root_match hn hw hw' e hf ht
  apply external_of_length hN
  rw [← send_card e _ _ hc]
  change 6 < (outside M).card
  rw [outside_len hw]; omega

lemma forward_mem (M : MapData) (k : ℕ) : (face M ^ k) M.root ∈ outside M :=
  mem_orbit.mpr (Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)

lemma mirror_properties {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hw : boundaryWord M M.root = boundary n) :
    let N : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip ((face M ^ (2*n+1)) M.root)⟩
    (IsPatch (boundary n) N ∧ boundaryWord N N.root = boundary n) ∧ Isomorphic N M := by
  intro N
  have hword : boundaryWord N N.root = boundary n :=
    mirror_word hM _ (Or.inl ⟨hw,rfl⟩)
  refine ⟨⟨mirror_patch hM _ (forward_mem M _) hword,hword⟩, Equiv.refl _, fun _ => rfl,
    Or.inr ⟨fun _ => rfl, ?_⟩⟩
  change (face M).SameCycle (M.flip (M.flip ((face M ^ (2*n+1)) M.root))) M.root
  rw [(hM.1 _).1]
  exact (mem_orbit.mp (forward_mem M _)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma opposite_not_out (M : MapData)
    (simple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e)
    (deg : ∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e))
    {d : Fin M.size} (hd : d ∈ outside M) : M.flip d ∉ outside M := by
  intro hfd
  have sc := (mem_orbit.mp hd).symm.trans (mem_orbit.mp hfd)
  have hf : (face M).SameCycle (face M d) (M.flip d) := by simpa using sc
  have ht : M.turn.SameCycle (face M d) (M.flip d) :=
    Equiv.Perm.sameCycle_apply_left.mpr Equiv.Perm.SameCycle.rfl
  have he : M.turn (M.flip d) = M.flip d := simple _ _ hf ht
  have hs : orbit M.turn (M.flip d) = {M.flip d} := by
    ext z
    simp only [mem_orbit, Finset.mem_singleton]
    exact ⟨fun h => (h.eq_of_left he).symm, fun h => h ▸ Equiv.Perm.SameCycle.rfl⟩
  have he1 : degree M (M.flip d) = 1 := by rw [degree, hs, Finset.card_singleton]
  rcases deg (M.flip d) with h | ⟨h,_⟩ <;> omega

/-- Transport a marked quotient by mutually inverse changes of coordinates. -/
lemma quotient_transport (X Y : MapData → Prop) (f g : MapData → MapData) :
  let R (P Q : MapData) := ∃ h : Fin P.size ≃ Fin Q.size,
    (∀ d, h (P.flip d) = Q.flip (h d)) ∧ (∀ d, h (P.turn d) = Q.turn (h d)) ∧ h P.root = Q.root
  (∀ M, X M → Y (f M)) → (∀ M, Y M → X (g M)) →
  (∀ M N, R M N → R (f M) (f N)) → (∀ M N, R M N → R (g M) (g N)) →
  (∀ M, X M → g (f M) = M) → (∀ M, Y M → f (g M) = M) →
  Nonempty ((Quot fun P Q : {M // X M} => R P.val Q.val) ≃
    (Quot fun P Q : {M // Y M} => R P.val Q.val)) := by
  intro R hX hY hf hg hgf hfg
  let F : {M // X M} → {M // Y M} := fun M => ⟨f M.val,hX _ M.property⟩
  let G : {M // Y M} → {M // X M} := fun M => ⟨g M.val,hY _ M.property⟩
  refine ⟨⟨Quot.map F (fun _ _ => hf _ _), Quot.map G (fun _ _ => hg _ _), ?_, ?_⟩⟩
  · refine Quot.ind (fun M => ?_)
    exact congrArg (Quot.mk _) (show G (F M) = M from Subtype.ext (hgf _ M.property))
  · refine Quot.ind (fun M => ?_)
    exact congrArg (Quot.mk _) (show F (G M) = M from Subtype.ext (hfg _ M.property))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma reroot_word {M : MapData} (u v : List ℕ) (hw : boundaryWord M M.root = u ++ v) :
    let N := {M with root := (face M ^ u.length) M.root}
    boundaryWord N N.root = v ++ u := by
  intro N
  have hL : (outside M).card = u.length + v.length := by
    simpa only [boundaryWord,List.length_map,List.length_range,List.length_append]
      using congrArg List.length hw
  have hN : outside N = outside M := orbit_eq (mem_orbit.mp (forward_mem M u.length)).symm
  refine List.ext_getElem ?_ (fun i hi hj => ?_)
  · simp only [boundaryWord,List.length_map,List.length_range,hN,hL,List.length_append,add_comm]
  rw [List.length_append] at hj
  simp only [boundaryWord,List.getElem_map,List.getElem_range]
  change degree M ((face M ^ i) ((face M ^ u.length) M.root)) = _
  rw [← Equiv.Perm.mul_apply, ← pow_add]
  by_cases hl : i < v.length
  · rw [word_degree hw (i+u.length) (by rw [List.length_append];omega),
      List.getElem_append_right (by omega), List.getElem_append_left hl]
    congr 1; omega
  · have he : i + u.length = i-v.length+(orbit (face M) M.root).card := by
      change _ = _+(outside M).card; omega
    rw [he, pow_add, Equiv.Perm.mul_apply,pow_card,
      word_degree hw (i-v.length) (by rw [List.length_append];omega),
      List.getElem_append_left (by omega), List.getElem_append_right (by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma rotate_quotients (B : MapData → Prop)
    (stable : ∀ M d, d ∈ outside M → B M → B {M with root := d}) :
  let W (w : List ℕ) :=
    Quot (fun P Q : {M : MapData // B M ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  ∀ u v, Nonempty (W (u ++ v) ≃ W (v ++ u)) := by
  intro W u v
  let f (u : List ℕ) (M : MapData) := {M with root := (face M ^ u.length) M.root}
  let X (w : List ℕ) (M : MapData) := B M ∧ boundaryWord M M.root = w
  have mv (u v : List ℕ) (M : MapData) (h : X (u ++ v) M) : X (v ++ u) (f u M) := by
    exact ⟨stable M _ (forward_mem M u.length) h.1,reroot_word u v h.2⟩
  have inv (u v : List ℕ) (M : MapData) (h : X (u ++ v) M) : f v (f u M) = M := by
    have hl : (outside M).card = u.length + v.length := by
      simpa only [boundaryWord,List.length_map,List.length_range,List.length_append]
        using congrArg List.length h.2
    have he : (face M ^ v.length) ((face M ^ u.length) M.root) = M.root := by
      rw [← Equiv.Perm.mul_apply, ← pow_add,add_comm,← hl]; exact pow_card _ _
    change {M with root := (face M ^ v.length) ((face M ^ u.length) M.root)} = M
    rw [he]
  have iso (u : List ℕ) (M N : MapData) (e : Fin M.size ≃ Fin N.size)
      (hf : ∀ d, e (M.flip d) = N.flip (e d)) (ht : ∀ d, e (M.turn d) = N.turn (e d))
      (hr : e M.root = N.root) : e (f u M).root = (f u N).root := by
    have hc : ∀ d, e (face M d) = face N (e d) := fun d => by simp [face,hf,ht]
    change e ((face M ^ u.length) M.root) = _
    rw [send_pow e _ _ hc,hr]
  exact quotient_transport (X (u++v)) (X (v++u)) (f u) (f v) (mv u v) (mv v u)
    (by rintro M N ⟨e,hf,ht,hr⟩; exact ⟨e,hf,ht,iso u M N e hf ht hr⟩)
    (by rintro M N ⟨e,hf,ht,hr⟩; exact ⟨e,hf,ht,iso v M N e hf ht hr⟩)
    (inv u v) (inv v u)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma rotate_words :
  let A (k : ℕ) (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    ((inside M).filter (fun F => F.card = 5)).card + k = 6
  let W (k : ℕ) (w : List ℕ) :=
    Quot (fun P Q : {M : MapData // A k M ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  ∀ k u v, Nonempty (W k (u ++ v) ≃ W k (v ++ u)) := by
  intro A W k u v
  refine rotate_quotients (A k) ?_ u v
  intro M d hd h
  have hN : outside {M with root := d} = outside M := orbit_eq (mem_orbit.mp hd).symm
  have hI : inside {M with root := d} = inside M := by rw [inside,hN]; rfl
  dsimp only [A]
  rw [hN,hI]
  exact h

/-- Reflection at the root edge fixes its two degree-two ends and reverses
the remaining boundary word. -/
lemma reverse_words :
  let A (k : ℕ) (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    ((inside M).filter (fun F => F.card = 5)).card + k = 6
  let W (k : ℕ) (w : List ℕ) :=
    Quot (fun P Q : {M : MapData // A k M ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  ∀ k (t : List ℕ), Nonempty (W k (2::2::t) ≃ W k (2::2::t.reverse)) := by
  intro A W k t
  let f (M : MapData) : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip M.root⟩
  let X (v : List ℕ) (M : MapData) := A k M ∧ boundaryWord M M.root = 2::2::v
  have mv (v : List ℕ) (M : MapData) (h : X v M) : X v.reverse (f M) := by
    have hN := (mirror_core M.root (orbit_self _ _) k h.1).1
    refine ⟨hN,?_⟩
    have hL : (outside M).card = v.length+2 := by
      simpa only [boundaryWord,List.length_map,List.length_range,List.length_cons]
        using congrArg List.length h.2
    have hl : (outside (f M)).card = v.length+2 := by
      have ho : (outside (f M)).map M.flip.toEmbedding = outside M :=
        across_out M h.1.1 M.root (orbit_self _ _)
      rwa [← ho, Finset.card_map] at hL
    refine List.ext_getElem ?_ (fun i hi hj => ?_)
    · simp only [boundaryWord,List.length_map,List.length_range,hl,List.length_cons,List.length_reverse]
    simp only [List.length_cons,List.length_reverse] at hj
    simp only [boundaryWord,List.getElem_map,List.getElem_range]
    have hdeg : degree (f M) ((face (f M) ^ i) (f M).root) =
        degree M ((face M ^ ((0+(outside M).card+1-i) % (outside M).card)) M.root) :=
      mirror_degree M h.1.1 0 i (by omega)
    rw [hdeg,hL,zero_add]
    match i with
    | 0 =>
      rw [Nat.sub_zero,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega),
        word_degree h.2 1 (by simp)]; rfl
    | 1 =>
      rw [Nat.add_sub_cancel, Nat.mod_self, word_degree h.2 0 (by simp)]; rfl
    | i+2 =>
      rw [Nat.mod_eq_of_lt (by omega), show v.length+2+1-(i+2) = v.length-1-i+2 by omega,
        word_degree h.2 _ (by simp only [List.length_cons];omega)]
      simp only [List.getElem_cons_succ,List.getElem_reverse]
  have inv (M : MapData) (h : A k M) : f (f M) = M := by
    dsimp only [f]
    rw [inv_inv,(h.1 M.root).1]
  have iso (M N : MapData) (e : Fin M.size ≃ Fin N.size)
      (hf : ∀ d, e (M.flip d) = N.flip (e d)) (ht : ∀ d, e (M.turn d) = N.turn (e d))
      (hr : e M.root = N.root) : e (f M).root = (f N).root :=
    (hf _).trans (congrArg N.flip hr)
  exact quotient_transport (X t) (X t.reverse) f f (mv t)
    (fun M h => by simpa only [List.reverse_reverse] using mv t.reverse M h)
    (by rintro M N ⟨e,hf,ht,hr⟩
        exact ⟨e,hf,send_inv e _ _ ht,iso M N e hf ht hr⟩)
    (by rintro M N ⟨e,hf,ht,hr⟩
        exact ⟨e,hf,send_inv e _ _ ht,iso M N e hf ht hr⟩)
    (fun M h => inv M h.1) (fun M h => inv M h.1)

lemma side_palindrome (a : ℕ) : side a ++ [2,2] = [2,2] ++ (side a).reverse := by
  have aux (a : ℕ) : (List.replicate a ([2,3] : List ℕ)).flatten ++ [2] =
      2 :: (List.replicate a ([2,3] : List ℕ)).flatten.reverse := by
    induction a with
    | zero => rfl
    | succ a ih =>
      conv_lhs => rw [List.replicate_succ,List.flatten_cons,List.append_assoc,ih]
      conv_rhs => rw [List.replicate_succ',List.flatten_append,List.flatten_cons,
        List.flatten_nil,List.append_nil,List.reverse_append]
      rfl
  change 2 :: ((List.replicate a ([2,3] : List ℕ)).flatten ++ [2,2]) = _
  rw [show ([2,2] : List ℕ) = [2] ++ [2] from rfl, ← List.append_assoc,aux]
  simp [side]

lemma word_transport :
  let A (k : ℕ) (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    ((inside M).filter (fun F => F.card = 5)).card + k = 6
  let W (k : ℕ) (w : List ℕ) :=
    Quot (fun P Q : {M : MapData // A k M ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let word (s : List ℕ) := s.foldl (fun w a => w ++ side a) []
  (∀ k a s, Nonempty (W k (word (a::s)) ≃ W k (word (s ++ [a])))) ∧
  (∀ k a b c d, Nonempty (W k (word [a,b,c,d]) ≃ W k (word [b,a,d,c]))) := by
  intro A W word
  have Cat (s w : List ℕ) :
      s.foldl (fun v a => v ++ side a) w = w ++ word s := by
    induction s generalizing w with
    | nil => simp [word]
    | cons a t ih =>
      have hw : word (a::t) = side a ++ word t := by
        dsimp only [word,List.foldl_cons,List.nil_append]
        exact ih _
      rw [List.foldl_cons,ih,hw,List.append_assoc]
  have rot (k a s) : Nonempty (W k (word (a::s)) ≃ W k (word (s ++ [a]))) := by
    have hw : word (a::s) = side a ++ word s := by
      dsimp only [word,List.foldl_cons,List.nil_append]; exact Cat _ _
    have hs : word (s++[a]) = word s ++ side a := by simp [word]
    rw [hw,hs]
    exact rotate_words k _ _
  refine ⟨rot,?_⟩
  intro k a b c d
  have eq : word [d,c,b,a] ++ [2,2] = [2,2] ++ (word [a,b,c,d]).reverse := by
    simp only [word,List.foldl_cons,List.foldl_nil,List.nil_append,List.reverse_append,List.append_assoc]
    rw [side_palindrome,← List.append_assoc (side b),side_palindrome]
    simp only [List.append_assoc]
    rw [← List.append_assoc (side c),side_palindrome]
    simp only [List.append_assoc]
    rw [← List.append_assoc (side d),side_palindrome]
    simp only [List.append_assoc]
  obtain ⟨t,ht⟩ : ∃ t, word [a,b,c,d] = 2::2::t := by
    cases a <;> simp [word,side,List.replicate_succ]
  have hr : word [d,c,b,a] = 2::2::t.reverse := by
    apply List.append_cancel_right (bs := [2,2])
    rw [eq,ht]
    simp [List.append_assoc]
  obtain ⟨e⟩ : Nonempty (W k (word [a,b,c,d]) ≃ W k (word [d,c,b,a])) := by
    rw [ht,hr]; exact reverse_words k t
  exact ⟨e.trans ((Classical.choice (rot k d [c,b,a])).trans
    (Classical.choice (rot k c [b,a,d])))⟩

/-- Along a run of degree-two vertices the inner face follows the outside
backwards. Five such vertices would already spend six edges of that face.
Closing it would force the next three to have degree at most two. -/
lemma no_five_twos :
  let A (k : ℕ) (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    ((inside M).filter (fun F => F.card = 5)).card + k = 6
  let W (k : ℕ) (w : List ℕ) :=
    Quot (fun P Q : {M : MapData // A k M ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  ∀ k t, IsEmpty (W k (2::2::2::2::2::3::t)) := by
  intro A W k t
  refine ⟨fun x => ?_⟩
  let M := x.out.val
  have ha : A k M := x.out.property.1
  have hw : boundaryWord M M.root = 2::2::2::2::2::3::t := x.out.property.2
  have hlen : 6 ≤ (outside M).card := by
    have h := congrArg List.length hw
    simp only [boundaryWord,List.length_map,List.length_range,List.length_cons] at h
    omega
  let z (i : ℕ) := (face M ^ i) M.root
  let u := (face M)⁻¹ M.root
  have zstep (i) : face M (z i) = z (i+1) := by
    simp only [z,pow_succ',Equiv.Perm.mul_apply]
  have fu : face M u = z 0 := by simp [z,u]
  have h3 : degree M (z 5) = 3 := word_degree hw 5 (by simp)
  have nodouble (j : ℕ) (hj : j = 1 ∨ j = 2) (he : (M.turn ^ j) (z 5) = z 5) : False := by
    have ht : (M.turn ^ j) (z 5) = (M.turn ^ 0) (z 5) := by simpa using he
    rw [powers_eq] at ht
    change j % degree M (z 5) = 0 % degree M (z 5) at ht
    rw [h3] at ht; omega
  have flip : ∀ d, M.flip (M.flip d) = d := fun d => (ha.1 d).1
  have back (v w : Fin M.size) (h : face M v = w) (h2 : degree M w = 2) :
      face M (M.flip w) = M.flip v := by
    have hh := pow_card M.turn w
    change (M.turn ^ degree M w) w = w at hh
    rw [h2,pow_two,Equiv.Perm.mul_apply] at hh
    change M.turn (M.flip (M.flip w)) = _
    rw [flip]
    exact M.turn.injective (hh.trans h.symm)
  let y := M.flip (z 4)
  have h5 : (face M ^ 5) y = M.flip u := by
    have h4 := back _ _ (zstep 3) (word_degree hw 4 (by simp))
    have h3' := back _ _ (zstep 2) (word_degree hw 3 (by simp))
    have h2 := back _ _ (zstep 1) (word_degree hw 2 (by simp))
    have h1 := back _ _ (zstep 0) (word_degree hw 1 (by simp))
    have h0 := back _ _ fu (word_degree hw 0 (by simp))
    dsimp only [y]
    rw [pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply,
      pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply,pow_one,h4,h3',h2,h1,h0]
  have hsame : ∀ u v : Fin M.size, (face M).SameCycle u v → M.turn.SameCycle u v → u = v :=
    ha.2.2.2.2.2.2.2.1
  have h5out : z 5 ∈ outside M := forward_mem M 5
  have hy : orbit (face M) y ∈ inside M := by
    refine Finset.mem_erase.mpr ⟨?_,orbit_mem _ _⟩
    intro eq
    have hy' : y ∈ outside M := eq ▸ orbit_self _ _
    have ht : M.turn y = z 5 := zstep 4
    have he := hsame y (z 5) ((mem_orbit.mp hy').symm.trans (mem_orbit.mp h5out))
      (by rw [← ht]; simp [Equiv.Perm.SameCycle.rfl])
    exact nodouble 1 (Or.inl rfl) (by rw [pow_one,← he,ht,he])
  have ret := pow_card (face M) y
  rcases ha.2.2.2.2.2.2.2.2.2.1 _ hy with h | h
  · rw [h,h5] at ret
    have he : u = z 4 := M.flip.injective ret
    rw [he,zstep] at fu
    have hp : (face M ^ 5) M.root = (face M ^ 0) M.root := fu
    rw [powers_eq] at hp
    change 5 % (outside M).card = 0 % (outside M).card at hp
    rw [Nat.mod_eq_of_lt (by omega),Nat.zero_mod] at hp
    omega
  · rw [h,pow_succ',Equiv.Perm.mul_apply,h5] at ret
    have ht : M.turn u = y := by
      change M.turn (M.flip (M.flip u)) = y at ret
      rwa [flip] at ret
    have h2 : (M.turn ^ 2) u = z 5 := by
      rw [pow_two,Equiv.Perm.mul_apply,ht]; exact zstep 4
    have hu : u ∈ outside M := by simp [outside,u,Equiv.Perm.SameCycle.rfl]
    have he := hsame u (z 5) ((mem_orbit.mp hu).symm.trans (mem_orbit.mp h5out))
      (by rw [← h2]; exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
    exact nodouble 2 (Or.inr rfl) (he ▸ h2)

lemma boundary_facts :
  let K (s : List ℕ) :=
    let w := s.foldl (fun w a => w ++ side a) []
    Quot (fun P Q : {M : MapData //
      (if s.length = 3 then IsPatch w M else
       (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
       ((inside M).filter (fun F => F.card = 5)).card + s.length = 6)
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  (∀ a : ℕ, ∀ s : List ℕ, 3 ≤ s.length → s.length ≤ 5 →
    Nonempty (K (a :: s) ≃ K (s ++ [a]))) ∧
  (∀ a b c d : ℕ, Nonempty (K [a,b,c,d] ≃ K [b,a,d,c])) ∧
  (∀ a, 0 < a → IsEmpty (K [a,0,0,0])) ∧
  (∀ a b, 0 < a+b → IsEmpty (K [a,b,0,0,0])) ∧
  (∀ a b, 0 < a+b → IsEmpty (K [a,b,0,0,0,0]))
    := by
  intro K
  let A (k : ℕ) (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    ((inside M).filter (fun F => F.card = 5)).card + k = 6
  let W (k : ℕ) (w : List ℕ) :=
    Quot (fun P Q : {M : MapData // A k M ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let word (s : List ℕ) := s.foldl (fun w a => w ++ side a) []
  have KW (s : List ℕ) (h : 3 < s.length) : K s = W s.length (word s) := by
    let G (B : MapData → Prop) :=
      Quot (fun P Q : {M : MapData // B M ∧ boundaryWord M M.root = word s} =>
        ∃ e : Fin P.val.size ≃ Fin Q.val.size,
          (∀ d, e (P.val.flip d) = Q.val.flip (e d)) ∧
          (∀ d, e (P.val.turn d) = Q.val.turn (e d)) ∧ e P.val.root = Q.val.root)
    have he : (fun M => if s.length = 3 then IsPatch (word s) M else A s.length M) = A s.length :=
      funext fun _ => if_neg (ne_of_gt h)
    exact congrArg G he
  obtain ⟨rot,rev⟩ := word_transport
  have mv (a : ℕ) (s : List ℕ) (h : 3 ≤ s.length) (_hu : s.length ≤ 5) :
      Nonempty (K (a :: s) ≃ K (s ++ [a])) := by
    rw [KW _ (by simp; omega), KW _ (by simp; omega)]
    simp only [List.length_cons,List.length_append,List.length_nil]
    exact rot _ _ _
  have forbidden (k a : ℕ) (s : List ℕ) :
      IsEmpty (W k (word (((a+1)::s) ++ [0,0,0]))) := by
    have he : word (((a+1)::s) ++ [0,0,0]) = word ((a+1)::s) ++ [2,2,2] := by
      simp [word,side]
    rw [he]
    obtain ⟨e⟩ := rotate_words k (word ((a+1)::s)) [2,2,2]
    have hw : word ((a+1)::s) = side (a+1) ++ word s := by
      have cat (t v : List ℕ) :
          t.foldl (fun u z => u ++ side z) v = v ++ word t := by
        induction t generalizing v with
        | nil => simp [word]
        | cons b t ih =>
          have hh : word (b::t) = side b ++ word t := by
            dsimp only [word,List.foldl_cons,List.nil_append]; exact ih _
          rw [List.foldl_cons,ih,hh,List.append_assoc]
      dsimp only [word,List.foldl_cons,List.nil_append]; exact cat _ _
    refine ⟨fun x => ?_⟩
    have y : W k ([2,2,2] ++ word ((a+1)::s)) := e x
    rw [hw] at y
    simp only [side,List.replicate_succ,List.flatten_cons,List.cons_append,List.nil_append] at y
    exact (no_five_twos k _).false y
  have ex (a : ℕ) (s : List ℕ) : IsEmpty (K (((a+1)::s) ++ [0,0,0])) := by
    rw [KW _ (by simp)]
    exact forbidden _ _ _
  refine ⟨mv, ?_,?_,?_,?_⟩
  · intro a b c d
    rw [KW _ (by simp),KW _ (by simp)]
    exact rev _ _ _ _ _
  · rintro (_|a) ha
    · omega
    · exact ex a []
  · rintro (_|a) b h
    · cases b with
      | zero => omega
      | succ b =>
        obtain ⟨e⟩ := mv 0 [b+1,0,0,0] (by simp) (by simp)
        exact ⟨fun x => (ex b [0]).false (e x)⟩
    · exact ex a [b]
  · rintro (_|a) b h
    · cases b with
      | zero => omega
      | succ b =>
        obtain ⟨e⟩ := mv 0 [b+1,0,0,0,0] (by simp) (by simp)
        exact ⟨fun x => (ex b [0,0]).false (e x)⟩
    · exact ex a [b,0]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma back_path {α : Type} {R : α → α → Prop} (hs : ∀ {a b}, R a b → R b a) {a b : α}
    (p : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single (hs h)).trans ih

/- A simple exterior cycle visiting every vertex gives both connectivity
conditions. Start immediately after the deleted vertex. -/
set_option maxHeartbeats 600000 in
lemma spanning_rim (M : MapData) (hf : ∀ d, M.flip (M.flip d) = d)
    (simple : ∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e)
    (all : ∀ d, ∃ z ∈ outside M, M.turn.SameCycle d z) :
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    (∀ v d e, ¬M.turn.SameCycle v d → ¬M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) := by
  have connect (v : Fin M.size) (del : Prop) :
      let ok (d) := del → ¬ M.turn.SameCycle v d
      let R (d e) := ok d ∧ ok e ∧ adjacent M d e
      ∀ d e, ok d → ok e → Relation.ReflTransGen R d e := by
    intro ok R
    obtain ⟨u,hu,hvu⟩ := all v
    let z (i : ℕ) := (face M ^ i) u
    let L := (orbit (face M) u).card
    have hl : 0 < L := Finset.card_pos.mpr ⟨u,orbit_self _ _⟩
    have zmem (i : ℕ) : (face M).SameCycle u (z i) :=
      Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
    have path (k : ℕ) (hk : 0 < k) (hg : ∀ i, 0 < i → i ≤ k → ok (z i)) :
        Relation.ReflTransGen R (z 1) (z k) := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases h : k = 0
        · subst k; exact .refl
        have hp := ih (by omega) (fun i hi h' => hg i hi (by omega))
        have hc : M.turn.SameCycle (M.flip (z k)) (z (k+1)) := by
          rw [show z (k+1) = M.turn (M.flip (z k)) by
            dsimp only [z]; rw [pow_succ',Equiv.Perm.mul_apply]; rfl]
          exact Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl
        have hnext := hg _ (by omega) (le_refl (k+1))
        have hmid : ok (M.flip (z k)) := fun hd hv => hnext hd (hv.trans hc)
        exact (hp.tail (show R (z k) (M.flip (z k)) from
          ⟨hg _ (by omega) (by omega),hmid,Or.inr rfl⟩)).tail ⟨hmid,hnext,Or.inl hc⟩
    have reach (d) (hd : ok d) : Relation.ReflTransGen R (z 1) d := by
      obtain ⟨x,hx,hdx⟩ := all d
      have hh : (face M).SameCycle u x := (mem_orbit.mp hu).symm.trans (mem_orbit.mp hx)
      obtain ⟨i,hi,hi'⟩ := pow_exists _ hh
      change i < L at hi
      obtain ⟨k,hk,hkL,he⟩ : ∃ k : ℕ, 0 < k ∧ k ≤ L ∧ z k = x := by
        by_cases h : i = 0
        · subst i
          simp only [pow_zero,Equiv.Perm.one_apply] at hi'
          exact ⟨L,hl,le_rfl,(pow_card _ _).trans hi'⟩
        · exact ⟨i,by omega,hi.le,hi'⟩
      have hg (j : ℕ) (hj : 0 < j) (hjk : j ≤ k) : ok (z j) := by
        intro hdel hv
        have hj' : z j = u := simple _ _ (zmem _).symm (hv.symm.trans hvu)
        have hp : (face M ^ j) u = (face M ^ 0) u := by simpa using hj'
        rw [powers_eq] at hp
        change j % L = 0 % L at hp
        have hjk' : j = k := by
          by_contra h
          rw [Nat.mod_eq_of_lt (by omega),Nat.zero_mod] at hp; omega
        rw [hjk',he] at hv
        exact hd hdel (hv.trans hdx.symm)
      have p := path k hk hg
      rw [← he] at hdx
      exact p.tail ⟨hg _ hk le_rfl,hd,Or.inl hdx.symm⟩
    have sym : ∀ {a b}, R a b → R b a := by
      rintro a b ⟨ha,hb,h⟩
      refine ⟨hb,ha,?_⟩
      rcases h with h|h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [← h,hf])
    exact fun d e hd he => (back_path sym (reach d hd)).trans (reach e he)
  constructor
  · intro d e
    exact @Relation.ReflTransGen.mono _ _ (adjacent M) (by intro x y h; exact h.2.2) d e
      (connect M.root False d e (by simp) (by simp))
  · intro v d e hd he
    exact @Relation.ReflTransGen.mono _ _ (avoiding M v)
      (by intro x y h; exact ⟨h.1 trivial,h.2.1 trivial,h.2.2⟩) d e
      (connect v True d e (fun _ => hd) (fun _ => he))

/-- Cycle labels can be checked by a single pass over the permutation and
a path from each dart to a chosen representative. -/
lemma labels {k n : ℕ} (r : Equiv.Perm (Fin k)) (v : Fin k → Fin n)
    (rep : Fin n → Fin k) (hv : ∀ x, v (r x) = v x)
    (hs : ∀ i, v (rep i) = i) (hr : ∀ x, r.SameCycle x (rep (v x))) :
    (∀ x y, r.SameCycle x y ↔ v x = v y) ∧ (orbits r).card = n := by
  classical
  have eq (x y) : r.SameCycle x y ↔ v x = v y := by
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply,hv,← ih]
    · intro h
      exact (hr x).trans (by rw [h]; exact (hr y).symm)
  refine ⟨eq,?_⟩
  have him : orbits r = Finset.univ.image (fun i => orbit r (rep i)) := by
    ext F
    simp only [orbits,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨v x,orbit_eq (hr x).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨rep i,rfl⟩
  rw [him,Finset.card_image_of_injective,Finset.card_univ,Fintype.card_fin]
  intro i j h
  change orbit r (rep i) = orbit r (rep j) at h
  have mem : rep j ∈ orbit r (rep i) := by rw [h]; exact orbit_self _ _
  simpa only [hs] using (eq _ _).mp (mem_orbit.mp mem)

/-- A map of connected patches which commutes with the two permutations
is onto. A singleton fibre above the root then forces every fibre to be
a singleton, by lifting walks. -/
lemma map_bijection (M N : MapData) (g : Fin M.size → Fin N.size)
    (hf : ∀ x, g (M.flip x) = N.flip (g x)) (ht : ∀ x, g (M.turn x) = N.turn (g x))
    (hr : g M.root = N.root) (uni : ∀ y, g y = N.root → y = M.root)
    (hc : ∀ a b, Relation.ReflTransGen (adjacent M) a b)
    (hd : ∀ a b, Relation.ReflTransGen (adjacent N) a b) :
    Function.Bijective g := by
  have hp (k : ℕ) (d : Fin M.size) : g ((M.turn ^ k) d) = (N.turn ^ k) (g d) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,ht,ih,pow_succ',Equiv.Perm.mul_apply]
  constructor
  · have singleton (x) (h : Relation.ReflTransGen (adjacent M) M.root x) :
        ∀ y, g y = g x → y = x := by
      induction h with
      | refl => intro y hy; exact uni y (hy.trans hr)
      | @tail a b _ hadj ih =>
        have lift (r : Equiv.Perm (Fin M.size)) (s : Equiv.Perm (Fin N.size))
            (comm : ∀ d, g (r d) = s (g d)) (h : r a = b) (y) (hy : g y = g b) : y = b := by
          have he : g (r.symm y) = g a := by
            apply s.injective
            rw [← comm,r.apply_symm_apply,hy,← h,comm]
          rw [← h, ← ih _ he, r.apply_symm_apply]
        rcases hadj with ht'|hf'
        · obtain ⟨k,hk⟩ := ht'.exists_nat_pow_eq
          exact lift _ _ (hp k) hk
        · exact lift _ _ hf hf'
    exact fun x y he => singleton y (hc _ _) x he
  · intro y
    have h : Relation.ReflTransGen (adjacent N) N.root y := hd _ _
    induction h with
    | refl => exact ⟨M.root,hr⟩
    | @tail a b _ h ih =>
      obtain ⟨x,hx⟩ := ih
      rcases h with h|h
      · obtain ⟨k,hk⟩ := h.exists_nat_pow_eq
        exact ⟨(M.turn ^ k) x,by rw [hp,hx,hk]⟩
      · exact ⟨M.flip x,by rw [hf,hx,h]⟩

lemma anchor_unique_root (M N : MapData) (g : Fin M.size → Fin N.size)
    (hf : ∀ x, g (M.flip x) = N.flip (g x)) (ht : ∀ x, g (M.turn x) = N.turn (g x))
    (hr : g M.root = N.root) (hm : (outside M).card = 10) (hn : (outside N).card = 10)
    (h6 : ∀ F ∈ inside M, F.card = 6) :
    ∀ y, g y = N.root → y = M.root := by
  have hp (k : ℕ) (d : Fin M.size) : g ((face M ^ k) d) = (face N ^ k) (g d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hc : ∀ z, g (face M z) = face N (g z) := fun z => by simp [face,hf,ht]
      rw [pow_succ',Equiv.Perm.mul_apply,hc,ih,pow_succ',Equiv.Perm.mul_apply]
  intro y hy
  have ho : y ∈ outside M := by
    by_contra h
    have hF : orbit (face M) y ∈ inside M := by
      refine Finset.mem_erase.mpr ⟨?_,orbit_mem _ _⟩
      intro he; exact h (he ▸ orbit_self _ _)
    have he := congrArg g (pow_card (face M) y)
    rw [h6 _ hF,hp,hy] at he
    have eq : (face N ^ 6) N.root = (face N ^ 0) N.root := by simpa using he
    rw [powers_eq] at eq
    change 6 % (outside N).card = 0 % (outside N).card at eq
    rw [hn] at eq; omega
  obtain ⟨i,hi,rfl⟩ := pow_exists _ (mem_orbit.mp ho)
  rw [hp,hr] at hy
  have eq : (face N ^ i) N.root = (face N ^ 0) N.root := by simpa using hy
  rw [powers_eq] at eq
  change i % (outside N).card = 0 % (outside N).card at eq
  change i < (outside M).card at hi
  rw [hm] at hi
  rw [hn,Nat.mod_eq_of_lt hi,Nat.zero_mod] at eq
  rw [eq]; simp

/- The starting map is two hexagons sharing an edge. Darts 0 through 9
walk the exterior, 10 through 19 are their reverses, and 20 and 21 are
the two directions along the common chord. The tables V and C are vertex
and face labels. Tables m and n certify paths to their representatives. -/
set_option maxHeartbeats 2500000 in
lemma two_hexagons :
  let A (k : ℕ) (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    ((inside M).filter (fun F => F.card = 5)).card + k = 6
  let F : Fin 22 → Fin 22 := ![10,11,12,13,14,15,16,17,18,19,0,1,2,3,4,5,6,7,8,9,21,20]
  let T : Fin 22 → Fin 22 := ![19,10,20,12,13,14,15,21,17,18,1,2,3,4,5,6,7,8,9,0,11,16]
  let B : Fin 22 → Fin 22 := ![19,10,11,12,13,14,15,16,17,18,1,20,3,4,5,6,21,8,9,0,2,7]
  let hf : ∀ d, F (F d) = d ∧ F d ≠ d := by decide
  let ht : Function.LeftInverse B T := by change ∀ i, B (T i) = i; decide
  let hb : Function.RightInverse B T := by change ∀ i, T (B i) = i; decide
  let M : MapData := ⟨22,⟨F,F,fun d => (hf d).1,fun d => (hf d).1⟩,⟨T,B,ht,hb⟩,0⟩
  A 6 M ∧ boundaryWord M M.root = [2,2,3,2,2,2,2,3,2,2] ∧
    (outside M).card = 10 ∧ ∀ F ∈ inside M, F.card = 6 := by
  intro A F T B hf ht hb M
  let V : Fin 22 → Fin 10 := ![0,1,2,3,4,5,6,7,8,9,1,2,3,4,5,6,7,8,9,0,2,7]
  let R : Fin 10 → Fin 22 := ![0,1,2,3,4,5,6,7,8,9]
  let C : Fin 22 → Fin 3 := ![0,0,0,0,0,0,0,0,0,0,1,1,2,2,2,2,2,1,1,1,2,1]
  let S : Fin 3 → Fin 22 := ![0,10,12]
  let m : Fin 22 → ℕ := ![0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,2,2]
  let n : Fin 22 → ℕ := ![0,9,8,7,6,5,4,3,2,1,0,1,0,1,2,3,4,3,4,5,5,2]
  have hv : ∀ x, V (T x) = V x := by decide
  have hs : ∀ i, V (R i) = i := by decide
  have hr : ∀ x : Fin 22, (M.turn ^ m x) x = R (V x) := by decide
  have ht1 : ∀ x, C (T (F x)) = C x := by decide
  have hs1 : ∀ i, C (S i) = i := by decide
  have hr1 : ∀ x : Fin 22, (face M ^ n x) x = S (C x) := by decide
  have hsimple : ∀ d e, C d = C e → V d = V e → d = e := by decide
  have hdegree : ∀ i : Fin 10, (Finset.univ.filter (fun x => V x = i)).card =
      if i = 2 ∨ i = 7 then 3 else 2 := by decide
  have hface : ∀ i : Fin 3, (Finset.univ.filter (fun x => C x = i)).card =
      if i = 0 then 10 else 6 := by decide
  have hword : (List.range 10).map (fun j => let i := V ((face M ^ j) M.root)
      if i = 2 ∨ i = 7 then 3 else 2) = ([2,2,3,2,2,2,2,3,2,2] : List ℕ) := by decide
  obtain ⟨veq,vnum⟩ := labels M.turn V R hv hs (fun x => by
    rw [← hr x]; exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  obtain ⟨ceq,cnum⟩ := labels (face M) C S ht1 hs1 (fun x => by
    rw [← hr1 x]; exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl)
  have simple (d e) (h : (face M).SameCycle d e) (t : M.turn.SameCycle d e) : d = e :=
    hsimple _ _ ((ceq _ _).mp h) ((veq _ _).mp t)
  have cover (d : Fin M.size) : ∃ z ∈ outside M, M.turn.SameCycle d z := by
    have hc : ∀ i, C (R i) = 0 := by decide
    refine ⟨R (V d),mem_orbit.mpr ((ceq _ _).mpr ?_),(veq _ _).mpr (hs _).symm⟩
    rw [hc]; rfl
  have deg (d : Fin M.size) : degree M d = if V d = 2 ∨ V d = 7 then 3 else 2 := by
    have e : orbit M.turn d = Finset.univ.filter (fun z => V z = V d) := by
      ext z; simp only [mem_orbit, Finset.mem_filter,Finset.mem_univ,true_and,veq,eq_comm]
    rw [degree,e,hdegree]
  have fac (d : Fin M.size) : (orbit (face M) d).card = if C d = 0 then 10 else 6 := by
    have e : orbit (face M) d = Finset.univ.filter (fun z => C z = C d) := by
      ext z; simp only [mem_orbit, Finset.mem_filter,Finset.mem_univ,true_and,ceq,eq_comm]
    rw [e,hface]
  have outsideLen : (outside M).card = 10 := by rw [outside,fac,if_pos (by rfl)]
  have inner (s) (h : s ∈ inside M) : s.card = 6 := by
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp h
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hmem
    have hC : C d ≠ 0 := fun h0 => hne (orbit_eq ((ceq d M.root).mpr h0))
    rw [fac,if_neg hC]
  obtain ⟨con,avoid⟩ := spanning_rim M (fun d => (hf d).1) simple cover
  refine ⟨⟨hf,?_,?_,con,by omega,avoid,?_,simple,?_,fun s h => Or.inr (inner s h),?_⟩,
    ?_,outsideLen,inner⟩
  · have h : ∀ d, V d ≠ V (F d) := by decide
    exact fun d h' => h d ((veq _ _).mp h')
  · have h : ∀ d e, V d = V e → V (F d) = V (F e) → d = e := by decide
    exact fun d e h1 h2 => h d e ((veq _ _).mp h1) ((veq _ _).mp h2)
  · rw [vnum,cnum]; change 10 + 3 = 22 / 2 + 2; norm_num
  · intro d
    rw [deg]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl,cover d⟩
  · have empty : (inside M).filter (fun s => s.card = 5) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro s h; rw [inner s h]; omega
    rw [empty,Finset.card_empty]
  · simp only [boundaryWord,outsideLen,deg]
    exact hword

/- In any filling of this word the four consecutive vertices of degree two
between the two threes force a chord, by closing their common hexagon.
The two orientations of this chord complete the map on darts. -/
set_option maxHeartbeats 1800000 in
lemma two_hexagon_iso :
  let A (k : ℕ) (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    ((inside M).filter (fun F => F.card = 5)).card + k = 6
  let F : Fin 22 → Fin 22 := ![10,11,12,13,14,15,16,17,18,19,0,1,2,3,4,5,6,7,8,9,21,20]
  let T : Fin 22 → Fin 22 := ![19,10,20,12,13,14,15,21,17,18,1,2,3,4,5,6,7,8,9,0,11,16]
  let B : Fin 22 → Fin 22 := ![19,10,11,12,13,14,15,16,17,18,1,20,3,4,5,6,21,8,9,0,2,7]
  let hf : ∀ d, F (F d) = d ∧ F d ≠ d := by decide
  let ht : Function.LeftInverse B T := by change ∀ i, B (T i) = i; decide
  let hb : Function.RightInverse B T := by change ∀ i, T (B i) = i; decide
  let M : MapData := ⟨22,⟨F,F,fun d => (hf d).1,fun d => (hf d).1⟩,⟨T,B,ht,hb⟩,0⟩
  ∀ N : MapData, A 6 N → boundaryWord N N.root = [2,2,3,2,2,2,2,3,2,2] →
    ∃ e : Fin M.size ≃ Fin N.size, (∀ d, e (M.flip d) = N.flip (e d)) ∧
      (∀ d, e (M.turn d) = N.turn (e d)) ∧ e M.root = N.root := by
  intro A F T B hf ht hb M N hN hw
  obtain ⟨hM,_,hm,h6M⟩ := two_hexagons
  have hn : (outside N).card = 10 := by
    simpa only [boundaryWord,List.length_map,List.length_range,List.length_cons,List.length_nil]
      using congrArg List.length hw
  have flip (d) : N.flip (N.flip d) = d := (hN.1 d).1
  let z (i : ℕ) := (face N ^ i) N.root
  have step (i : ℕ) : N.turn (N.flip (z i)) = z (i+1) := by
    dsimp only [z]
    rw [pow_succ',Equiv.Perm.mul_apply]; rfl
  have last : N.turn (N.flip (z 9)) = z 0 := by
    rw [step]
    have hh := pow_card (face N) N.root
    change (face N ^ (outside N).card) N.root = _ at hh
    rw [hn] at hh
    simpa only [z,pow_zero,Equiv.Perm.one_apply] using hh
  have back (x y : Fin N.size) (he : N.turn (N.flip x) = y) (h : degree N y = 2) :
      N.turn y = N.flip x := by
    have hh := pow_card N.turn y
    change (N.turn ^ degree N y) y = y at hh
    rw [h,pow_two,Equiv.Perm.mul_apply] at hh
    exact N.turn.injective (hh.trans he.symm)
  have corner (x y : Fin N.size) (he : N.turn (N.flip x) = y) (h : degree N y = 3) :
      N.turn (N.turn y) = N.flip x := by
    have hh := pow_card N.turn y
    change (N.turn ^ degree N y) y = y at hh
    rw [h,pow_succ',Equiv.Perm.mul_apply,pow_two,Equiv.Perm.mul_apply] at hh
    exact N.turn.injective (hh.trans he.symm)
  have t0 := back _ _ last (word_degree hw 0 (by simp))
  have t1 := back _ _ (step 0) (word_degree hw 1 (by simp))
  have t2 := corner _ _ (step 1) (word_degree hw 2 (by simp))
  have t3 := back _ _ (step 2) (word_degree hw 3 (by simp))
  have t4 := back _ _ (step 3) (word_degree hw 4 (by simp))
  have t5 := back _ _ (step 4) (word_degree hw 5 (by simp))
  have t6 := back _ _ (step 5) (word_degree hw 6 (by simp))
  have t7 := corner _ _ (step 6) (word_degree hw 7 (by simp))
  have t8 := back _ _ (step 7) (word_degree hw 8 (by simp))
  have t9 := back _ _ (step 8) (word_degree hw 9 (by simp))
  have chord : N.flip (N.turn (z 2)) = N.turn (z 7) := by
    have hI : orbit (face N) (N.flip (z 6)) ∈ inside N := by
      refine Finset.mem_erase.mpr ⟨?_,orbit_mem _ _⟩
      intro eq
      have hx : z 7 ∈ orbit (face N) (N.flip (z 6)) := by rw [eq]; exact forward_mem N 7
      have hy : N.turn.SameCycle (N.flip (z 6)) (z 7) := by
        rw [← step 6]; simp [Equiv.Perm.SameCycle.rfl]
      have he : N.flip (z 6) = z 7 := hN.2.2.2.2.2.2.2.1 _ _ (mem_orbit.mp hx) hy
      have he' : (N.turn ^ 1) (z 7) = (N.turn ^ 0) (z 7) := by
        rw [pow_one,pow_zero,Equiv.Perm.one_apply,← he,step 6,he]
      rw [powers_eq] at he'
      change 1 % degree N (z 7) = 0 % degree N (z 7) at he'
      have h7 : degree N (z 7) = 3 := word_degree hw 7 (by simp)
      rw [h7] at he'; omega
    have h6 : (orbit (face N) (N.flip (z 6))).card = 6 := by
      rcases hN.2.2.2.2.2.2.2.2.2.1 _ hI with h|h
      · have hc := hN.2.2.2.2.2.2.2.2.2.2
        have hp : 0 < ((inside N).filter (fun F => F.card = 5)).card :=
          Finset.card_pos.mpr ⟨_,Finset.mem_filter.mpr ⟨hI,h⟩⟩
        omega
      · exact h
    have next (x) : face N (N.flip x) = N.turn x := by simp [face,flip]
    have hh := pow_card (face N) (N.flip (z 6))
    rw [h6,pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply,
      pow_succ',Equiv.Perm.mul_apply,pow_succ',Equiv.Perm.mul_apply,
      pow_succ',Equiv.Perm.mul_apply,pow_one,next,t6,next,t5,next,t4,next,t3,next] at hh
    exact N.turn.injective (hh.trans t7.symm)
  let g : Fin 22 → Fin N.size :=
    ![z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 7,z 8,z 9,
      N.flip (z 0),N.flip (z 1),N.flip (z 2),N.flip (z 3),N.flip (z 4),
      N.flip (z 5),N.flip (z 6),N.flip (z 7),N.flip (z 8),N.flip (z 9),
      N.turn (z 2), N.turn (z 7)]
  have gf (i) : g (F i) = N.flip (g i) := by
    fin_cases i
    all_goals first | rfl | exact (flip _).symm | exact chord.symm |
      exact (flip _).symm.trans (congrArg N.flip chord)
  have gt (i) : g (T i) = N.turn (g i) := by
    fin_cases i
    · exact t0.symm
    · exact t1.symm
    · rfl
    · exact t3.symm
    · exact t4.symm
    · exact t5.symm
    · exact t6.symm
    · rfl
    · exact t8.symm
    · exact t9.symm
    · exact (step 0).symm
    · exact (step 1).symm
    · exact (step 2).symm
    · exact (step 3).symm
    · exact (step 4).symm
    · exact (step 5).symm
    · exact (step 6).symm
    · exact (step 7).symm
    · exact (step 8).symm
    · exact last.symm
    · exact t2.symm
    · exact t7.symm
  have gr : g M.root = N.root := by change z 0 = N.root; simp [z]
  have uni := anchor_unique_root M N g gf gt gr hm hn h6M
  have bij := map_bijection M N g gf gt gr uni hM.2.2.2.1 hN.2.2.2.1
  exact ⟨Equiv.ofBijective g bij,gf,gt,gr⟩

lemma start :
  let K (s : List ℕ) :=
    let w := s.foldl (fun w a => w ++ side a) []
    Quot (fun P Q : {M : MapData //
      (if s.length = 3 then IsPatch w M else
       (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
       ((inside M).filter (fun F => F.card = 5)).card + s.length = 6)
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  Nat.card (K [1,0,0,1,0,0]) = 1 := by
  intro K
  let F : Fin 22 → Fin 22 := ![10,11,12,13,14,15,16,17,18,19,0,1,2,3,4,5,6,7,8,9,21,20]
  let T : Fin 22 → Fin 22 := ![19,10,20,12,13,14,15,21,17,18,1,2,3,4,5,6,7,8,9,0,11,16]
  let B : Fin 22 → Fin 22 := ![19,10,11,12,13,14,15,16,17,18,1,20,3,4,5,6,21,8,9,0,2,7]
  let hf : ∀ d, F (F d) = d ∧ F d ≠ d := by decide
  let ht : Function.LeftInverse B T := by change ∀ i, B (T i) = i; decide
  let hb : Function.RightInverse B T := by change ∀ i, T (B i) = i; decide
  let M : MapData := ⟨22,⟨F,F,fun d => (hf d).1,fun d => (hf d).1⟩,⟨T,B,ht,hb⟩,0⟩
  obtain ⟨hM,hw,_,_⟩ := two_hexagons
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨Quot.mk _ ⟨M,hM,hw⟩,?_⟩
  refine Quot.ind (fun N => ?_)
  symm
  exact Quot.sound (two_hexagon_iso N.val N.property.1 N.property.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
set_option maxHeartbeats 1100000 in
lemma orient_representative (n : ℕ) (c : Classes (boundary n)) :
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 2)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 2) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let aut (M : MapData) : Subgroup (Equiv.Perm (Fin M.size)) :=
    Subgroup.centralizer {M.flip} ⊓
    (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
      (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
    MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
  let stab (M : MapData) : Subgroup (Equiv.Perm (Fin 2)) :=
    let corners (i : Fin 2) : Set (Fin M.size) :=
      let z := (face M ^ ((2*n+1)*i.val)) M.root
      {z,M.flip z}
    Subgroup.closure {s | ∃ h ∈ aut M, ∀ i, h • corners i = corners (s i)}
  ∃ P : MapData, IsPatch (boundary n) P ∧ boundaryWord P P.root = boundary n ∧
    Isomorphic P c.out.val ∧ symm n c = stab P := by
  classical
  intro symm aut stab
  let M := c.out.val
  have hM : IsPatch (boundary n) M := c.out.property
  have hex : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
      boundaryWord M z = (boundary n).reverse := hM.2.2.2.2.2.2.2.2.2.2.2.2
  let d := Classical.choose hex
  have hd : d ∈ outside M := (Classical.choose_spec hex).1
  let P := {M with root := d}
  have ho : outside P = outside M := (reroot hM d hd).1
  have hP : IsPatch (boundary n) P := (reroot hM d hd).2.1
  have hb : boundaryWord P P.root = boundaryWord M d := (reroot hM d hd).2.2
  let C (i : Fin 2) : Set (Fin M.size) :=
    let j := (2*n+1)*i.val
    let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
    let z := (face M ^ k) d
    {z,M.flip z}
  have hs : symm n c = Subgroup.closure {s | ∃ h ∈ aut M, ∀ i, h • C i = C (s i)} := by
    dsimp only [symm]
    rw [dif_pos hex]
  by_cases hfwd : boundaryWord M d = boundary n
  · refine ⟨P,hP,hb.trans hfwd,⟨Equiv.refl _,fun _ => rfl,
      Or.inl ⟨fun _ => rfl, (mem_orbit.mp hd).symm⟩⟩, ?_⟩
    have ha : aut P = aut M := by dsimp only [aut]; rw [ho]
    rw [hs]
    dsimp only [stab]
    rw [ha]
    simp only [C, if_pos hfwd]
    rfl
  · have hr : boundaryWord P P.root = (boundary n).reverse :=
      hb.trans ((Classical.choose_spec hex).2.resolve_left hfwd)
    let k := 6*n+5
    let z := (face P ^ k) P.root
    let N : MapData := ⟨P.size,P.flip,P.turn⁻¹,P.flip z⟩
    have hz : z ∈ outside P := forward_mem P _
    have hw : boundaryWord N N.root = boundary n :=
      mirror_word hP k (Or.inr ⟨hr,rfl⟩)
    have hN : IsPatch (boundary n) N := mirror_patch hP z hz hw
    have hflip : ∀ u, M.flip (M.flip u) = u := fun u => (hM.1 u).1
    have hzM : z ∈ outside M := ho ▸ hz
    have his : Isomorphic N M := by
      refine ⟨Equiv.refl _,fun _ => rfl, Or.inr ⟨fun _ => rfl, ?_⟩⟩
      change (face M).SameCycle (M.flip (M.flip z)) M.root
      rw [hflip]; exact (mem_orbit.mp hzM).symm
    refine ⟨N,hN,hw,his, ?_⟩
    have ha : aut N = aut M := by
      have ht : ({N.turn,N.turn⁻¹} : Set (Equiv.Perm (Fin M.size))) = {M.turn,M.turn⁻¹} := by
        change ({M.turn⁻¹,(M.turn⁻¹)⁻¹} : Set _) = _
        rw [inv_inv,Set.pair_comm]
      have he : (outside N).map M.flip.toEmbedding = outside M :=
        (across_out P hP.1 z hz).trans ho
      have hout (u : Fin M.size) : u ∈ outside N ↔ M.flip u ∈ outside M := by
        rw [← he]; exact (Finset.mem_map' M.flip.toEmbedding).symm
      have hu : {u | u ∈ outside N ∨ N.flip u ∈ outside N} =
          {u | u ∈ outside M ∨ M.flip u ∈ outside M} := by
        ext u
        change (u ∈ outside N ∨ M.flip u ∈ outside N) ↔ _
        rw [hout,hout,hflip,or_comm]; rfl
      dsimp only [aut]
      rw [ht,hu]
    have heq (i : Fin 2) : C i =
        let y := (face N ^ ((2*n+1)*i.val)) N.root
        ({y,N.flip y} : Set (Fin N.size)) := by
      let j := (2*n+1)*i.val
      have hj : j ≤ k := by
        dsimp only [j,k]; fin_cases i <;> simp; omega
      have hc : ∀ u, M.flip (face N u) = (face M)⁻¹ (M.flip u) := across P hP.1 z
      have hy : (face N ^ j) N.root = M.flip ((face M ^ (k-j)) d) := by
        apply M.flip.injective
        rw [send_pow M.flip _ _ hc, hflip ((face M ^ (k-j)) d)]
        change ((face M)⁻¹ ^ j) (M.flip (M.flip ((face M ^ k) d))) = _
        rw [hflip]
        conv_lhs => rw [← Nat.add_sub_of_le hj]
        rw [pow_add, Equiv.Perm.mul_apply, inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel,
          Equiv.Perm.one_apply]
      dsimp only [C]
      rw [if_neg hfwd, word_len, show 6*n+7-2 = k by unfold k; omega]
      change _ = ({(face N ^ j) N.root,M.flip ((face N ^ j) N.root)} : Set _)
      rw [hy,hflip,Set.pair_comm]
    rw [hs]
    dsimp only [stab]
    rw [ha]
    simp only [heq]
    rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma automorphism_test (M : MapData) (h : Equiv.Perm (Fin M.size)) :
  let aut (M : MapData) : Subgroup (Equiv.Perm (Fin M.size)) :=
    Subgroup.centralizer {M.flip} ⊓
    (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
      (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
    MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
  h ∈ aut M ↔
    ((∀ z, h (M.flip z) = M.flip (h z)) ∧
      ((∀ z, h (M.turn z) = M.turn (h z)) ∨ (∀ z, h (M.turn z) = M.turn⁻¹ (h z)))) ∧
    ∀ z, (h z ∈ outside M ∨ M.flip (h z) ∈ outside M) ↔
      (z ∈ outside M ∨ M.flip z ∈ outside M) := by
  dsimp only
  have hcent : h ∈ Subgroup.centralizer ({M.flip} : Set (Equiv.Perm (Fin M.size))) ↔
      ∀ z, h (M.flip z) = M.flip (h z) := by
    rw [Subgroup.mem_centralizer_iff]
    constructor
    · intro hc z
      have h1 := Equiv.Perm.ext_iff.mp (hc M.flip rfl) z
      exact h1.symm
    · intro hf y hy
      rw [Set.mem_singleton_iff.mp hy]
      ext z; simp [Equiv.Perm.mul_apply, hf]
  have hconj : h ∈ (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn, M.turn⁻¹} : Set _)).comap
      (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ↔
      (∀ z, h (M.turn z) = M.turn (h z)) ∨ (∀ z, h (M.turn z) = M.turn⁻¹ (h z)) := by
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
    constructor
    · intro hs
      have hmem : ConjAct.toConjAct h • M.turn ∈ ({M.turn, M.turn⁻¹} : Set _) := by
        rw [← hs, Set.smul_set_insert]
        exact Set.mem_insert _ _
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] at hmem
      rcases hmem with ht | ht
      · left; intro z
        have := Equiv.Perm.ext_iff.mp ht (h z)
        simpa [Equiv.Perm.mul_apply] using this
      · right; intro z
        have := Equiv.Perm.ext_iff.mp ht (h z)
        simpa [Equiv.Perm.mul_apply] using this
    · intro htr
      rcases htr with ht | ht
      · have h1 : h * M.turn * h⁻¹ = M.turn := by ext z; simp [Equiv.Perm.mul_apply, ht]
        have h2 : h * M.turn⁻¹ * h⁻¹ = M.turn⁻¹ := by
          have := congrArg Inv.inv h1; simpa [mul_inv_rev, mul_assoc] using this
        ext y; simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inl h1; exact Or.inr h2
        · rintro (rfl | rfl); exact ⟨M.turn, Or.inl rfl, h1⟩; exact ⟨M.turn⁻¹, Or.inr rfl, h2⟩
      · have h1 : h * M.turn * h⁻¹ = M.turn⁻¹ := by ext z; simp [Equiv.Perm.mul_apply, ht]
        have h2 : h * M.turn⁻¹ * h⁻¹ = M.turn := by
          have := congrArg Inv.inv h1; simpa [mul_inv_rev, mul_assoc] using this
        ext y; simp only [Set.mem_smul_set, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, rfl | rfl, rfl⟩; exact Or.inr h1; exact Or.inl h2
        · rintro (rfl | rfl); exact ⟨M.turn⁻¹, Or.inr rfl, h2⟩; exact ⟨M.turn, Or.inl rfl, h1⟩
  have hstab_iff : h ∈ MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M} ↔
      ∀ z, (h z ∈ outside M ∨ M.flip (h z) ∈ outside M) ↔ (z ∈ outside M ∨ M.flip z ∈ outside M) := by
    rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro hs z
      have hm : h z ∈ h • ({w | w ∈ outside M ∨ M.flip w ∈ outside M} : Set _) ↔
          h z ∈ {w | w ∈ outside M ∨ M.flip w ∈ outside M} := by rw [hs]
      simpa [Set.mem_smul_set_iff_inv_smul_mem] using hm.symm
    · intro hiff
      ext w
      simp only [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq]
      have := hiff (h⁻¹ w)
      simpa [Equiv.Perm.smul_def] using this.symm
  rw [Subgroup.mem_inf, Subgroup.mem_inf, hcent, hconj, hstab_iff]

lemma swaps_or_one (s : Equiv.Perm (Fin 2)) : s = 1 ∨ s = Equiv.swap 0 1 := by
  revert s; decide

lemma swap_closure (S : Set (Equiv.Perm (Fin 2))) :
    Equiv.swap (0 : Fin 2) 1 ∈ Subgroup.closure S ↔ Equiv.swap (0 : Fin 2) 1 ∈ S := by
  refine ⟨?_, fun h => Subgroup.subset_closure h⟩
  intro h
  by_contra no
  have hbot : Subgroup.closure S ≤ ⊥ := by
    apply (Subgroup.closure_le _).mpr
    intro s hs
    rcases swaps_or_one s with rfl | rfl
    · exact Subgroup.one_mem _
    · exact (no hs).elim
  exact (by decide : Equiv.swap (0 : Fin 2) 1 ≠ 1) (Subgroup.mem_bot.mp (hbot h))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
set_option maxHeartbeats 350000 in
lemma swap_criterion {M : MapData} {n : ℕ} (hn : 0 < n)
    (hM : IsPatch (boundary n) M) (hw : boundaryWord M M.root = boundary n) :
  let aut (M : MapData) : Subgroup (Equiv.Perm (Fin M.size)) :=
    Subgroup.centralizer {M.flip} ⊓
    (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
      (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
    MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
  let stab (M : MapData) : Subgroup (Equiv.Perm (Fin 2)) :=
    let corners (i : Fin 2) : Set (Fin M.size) :=
      let z := (face M ^ ((2*n+1)*i.val)) M.root
      {z,M.flip z}
    Subgroup.closure {s | ∃ h ∈ aut M, ∀ i, h • corners i = corners (s i)}
  Equiv.swap (0 : Fin 2) 1 ∈ stab M ↔
    ∃ h : Equiv.Perm (Fin M.size), (∀ z, h (M.flip z) = M.flip (h z)) ∧
      (∀ z, h (M.turn z) = M.turn⁻¹ (h z)) ∧
      h M.root = M.flip ((face M ^ (2*n+1)) M.root) := by
  intro aut stab
  let z := (face M ^ (2*n+1)) M.root
  let N : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip z⟩
  let C (i : Fin 2) : Set (Fin M.size) :=
    let y := (face M ^ ((2*n+1)*i.val)) M.root
    {y,M.flip y}
  have C₀ : C 0 = {M.root,M.flip M.root} := by simp [C]
  have C₁ : C 1 = {z,M.flip z} := by simp [C,z]
  have hf : ∀ x, M.flip (M.flip x) = x := fun x => (hM.1 x).1
  have hz : z ∈ outside M := forward_mem M _
  have hzc : z ≠ M.root := by
    intro he
    have heq : (face M ^ (2*n+1)) M.root = (face M ^ 0) M.root := he
    rw [powers_eq] at heq
    change (2*n+1) % (outside M).card = 0 % (outside M).card at heq
    rw [outside_len hw, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at heq
    omega
  change Equiv.swap (0 : Fin 2) 1 ∈ Subgroup.closure
    {s : Equiv.Perm (Fin 2) | ∃ h ∈ aut M, ∀ i, h • C i = C (s i)} ↔ _
  rw [swap_closure, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h,ha,hc⟩
    obtain ⟨⟨hf', ht | ht⟩,_⟩ := (automorphism_test M h).mp ha
    · have hr := map_root hn hw hM hw h hf' ht
      have hs := hc 0
      rw [Equiv.swap_apply_left, C₀, C₁] at hs
      have hm : h M.root ∈ ({z,M.flip z} : Set _) := by
        rw [← hs, Set.smul_set_insert]
        exact Set.mem_insert _ _
      rw [hr, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h | h
      · exact (hzc h.symm).elim
      · exfalso
        apply opposite_not_out M hM.2.2.2.2.2.2.2.1 hM.2.2.2.2.2.2.2.2.1 hz
        rw [← h]
        exact orbit_self _ _
    · have hN : IsPatch (boundary n) N ∧ boundaryWord N N.root = boundary n :=
        (mirror_properties hM hw).1
      exact ⟨h,hf',ht,map_root hn hw hN.1 hN.2 h hf' ht⟩
  · rintro ⟨h,hf',ht,hr⟩
    have hr' : h M.root = M.flip z := hr
    let e := h.trans M.flip
    have he : ∀ x, e (face M x) = (face M)⁻¹ (e x) := by
      intro x
      have hx := across M hM.1 z (h x)
      change M.flip (h (M.turn (M.flip x))) = _
      rw [ht,hf']
      exact hx
    have hroot : e M.root = z := by simp [e, hr', hf]
    have hnext : h z = M.flip M.root := by
      apply M.flip.injective
      rw [hf]
      change e ((face M ^ (2*n+1)) M.root) = M.root
      rw [send_pow e _ _ he, hroot]
      dsimp only [z]
      rw [inv_pow, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    refine ⟨h, (automorphism_test M h).mpr ⟨⟨hf',Or.inr ht⟩, ?_⟩, ?_⟩
    · have out (x) : M.flip (h x) ∈ outside M ↔ x ∈ outside M := by
        have hh := send_cycle e _ _ he M.root x
        rw [Equiv.Perm.sameCycle_inv, hroot] at hh
        change e x ∈ orbit (face M) M.root ↔ x ∈ orbit (face M) M.root
        conv_lhs => rw [orbit_eq (mem_orbit.mp hz)]
        rw [mem_orbit, mem_orbit, hh]
      intro x
      have hx := out (M.flip x)
      rw [hf',hf] at hx
      rw [hx, out, or_comm]
    · intro i
      fin_cases i
      · change h • C 0 = C (Equiv.swap (0 : Fin 2) 1 0)
        rw [C₀, Equiv.swap_apply_left, C₁, Set.smul_set_insert, Set.smul_set_singleton]
        simp only [Equiv.Perm.smul_def, hf', hr', hf, Set.pair_comm]
      · change h • C 1 = C (Equiv.swap (0 : Fin 2) 1 1)
        rw [C₁, Equiv.swap_apply_right, C₀, Set.smul_set_insert, Set.smul_set_singleton]
        simp only [Equiv.Perm.smul_def, hf', hnext, hf, Set.pair_comm]

/-- A fibre consisting of two possibly equal points is a coset space
when coincidence is equivalent to the transposition lying in the subgroup. -/
lemma binary_fibre {Y : Type} (S : Subgroup (Equiv.Perm (Fin 2)))
    (a b : Y) (cov : ∀ y, y = a ∨ y = b) (eq : a = b ↔ Equiv.swap (0 : Fin 2) 1 ∈ S) :
    Nonempty (MulAction.fixedBy ((Equiv.Perm (Fin 2)) ⧸ S) (1 : Equiv.Perm (Fin 2)) ≃ Y) := by
  let v : Equiv.Perm (Fin 2) → Y := fun g => if g = 1 then a else b
  have m1 : v 1 = a := if_pos rfl
  have mt : v (Equiv.swap 0 1) = b := if_neg (by decide)
  have rel (g k : Equiv.Perm (Fin 2)) :
      v g = v k ↔ (QuotientGroup.mk g : Equiv.Perm (Fin 2) ⧸ S) = QuotientGroup.mk k := by
    rw [QuotientGroup.eq]
    rcases swaps_or_one g with rfl | rfl <;> rcases swaps_or_one k with rfl | rfl
    · simp
    · simpa only [m1,mt,inv_one,one_mul] using eq
    · rw [mt,m1,mul_one,Subgroup.inv_mem_iff,eq_comm,eq]
    · simp
  let f : Equiv.Perm (Fin 2) ⧸ S → Y := Quotient.lift v (by
    intro g k h
    exact (rel g k).mpr (Quotient.sound h))
  have bij : Function.Bijective f := by
    constructor
    · intro g k
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective g
      obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective k
      exact (rel g k).mp
    · intro y
      rcases cov y with rfl | rfl
      · exact ⟨QuotientGroup.mk 1,m1⟩
      · exact ⟨QuotientGroup.mk (Equiv.swap 0 1),mt⟩
  have u : MulAction.fixedBy ((Equiv.Perm (Fin 2)) ⧸ S) (1 : Equiv.Perm (Fin 2)) ≃
      (Equiv.Perm (Fin 2) ⧸ S) := Equiv.subtypeUnivEquiv (fun x => by simp)
  exact ⟨u.trans (Equiv.ofBijective f bij)⟩

lemma quot_exact {A : Type} {R : A → A → Prop} (h : Equivalence R) {a b : A}
    (eq : Quot.mk R a = Quot.mk R b) : R a b := by
  let s : Setoid A := ⟨R,h⟩
  exact @Quotient.exact _ s a b eq

lemma marked_equivalence (B : MapData → Prop) :
    Equivalence (fun P Q : {M : MapData // B M} =>
      ∃ e : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, e (P.val.flip d) = Q.val.flip (e d)) ∧
        (∀ d, e (P.val.turn d) = Q.val.turn (e d)) ∧ e P.val.root = Q.val.root) := by
  refine ⟨fun _ => ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,rfl⟩, ?_, ?_⟩
  · rintro P Q ⟨e,hf,ht,hz⟩
    refine ⟨e.symm, fun d => ?_, fun d => ?_, ?_⟩
    · apply e.injective; simp [hf]
    · apply e.injective; simp [ht]
    · rw [← hz, e.symm_apply_apply]
  · rintro P Q R ⟨e,hf,ht,hz⟩ ⟨f,hf',ht',hz'⟩
    exact ⟨e.trans f, fun _ => by simp [hf,hf'], fun _ => by simp [ht,ht'], by simp [hz,hz']⟩

/-- The identity fixed count in the parent step counts oriented maps with
the short side at the root. This does not assume finiteness. -/
lemma orientations (n : ℕ) (hn : 0 < n) :
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 2)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 2) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let fixed (n : ℕ) (g : Equiv.Perm (Fin 2)) :=
    Nat.card (Σ c : Classes (boundary n), MulAction.fixedBy ((Equiv.Perm (Fin 2)) ⧸ symm n c) g)
  let A := {M : MapData // IsPatch (boundary n) M ∧ boundaryWord M M.root = boundary n}
  let R (P Q : A) := ∃ e : Fin P.val.size ≃ Fin Q.val.size,
    (∀ d, e (P.val.flip d) = Q.val.flip (e d)) ∧
    (∀ d, e (P.val.turn d) = Q.val.turn (e d)) ∧ e P.val.root = Q.val.root
  fixed n 1 = Nat.card (Quot R) := by
  classical
  intro symm fixed A R
  let U := {M : MapData // IsPatch (boundary n) M}
  let forget (P : A) : U := ⟨P.val,P.property.1⟩
  let F : Quot R → Classes (boundary n) :=
    Quot.lift (fun P => Quot.mk _ (forget P)) (by
      rintro P Q ⟨e,hf,ht,hr⟩
      apply Quot.sound
      exact ⟨e,hf,Or.inl ⟨ht, by rw [hr]⟩⟩)
  have allFibres (c : Classes (boundary n)) :
      Nonempty (MulAction.fixedBy (Equiv.Perm (Fin 2) ⧸ symm n c) (1 : Equiv.Perm (Fin 2)) ≃
        {x // F x = c}) := by
    obtain ⟨M,hM,hw,hi,hs⟩ := orient_representative n c
    let N : MapData := ⟨M.size,M.flip,M.turn⁻¹,M.flip ((face M ^ (2*n+1)) M.root)⟩
    have hN : IsPatch (boundary n) N ∧ boundaryWord N N.root = boundary n :=
      (mirror_properties hM hw).1
    let x : A := ⟨M,hM,hw⟩
    let y : A := ⟨N,hN⟩
    have hx : F (Quot.mk R x) = c := by
      refine Eq.trans ?_ (Quot.out_eq c)
      change Quot.mk _ (forget x) = _
      exact Quot.sound hi
    have hy : F (Quot.mk R y) = c := by
      refine Eq.trans ?_ hx
      change Quot.mk _ (forget y) = Quot.mk _ (forget x)
      exact Quot.sound (mirror_properties hM hw).2
    refine binary_fibre (symm n c) ⟨Quot.mk R x,hx⟩ ⟨Quot.mk R y,hy⟩ ?_ ?_
    · rintro ⟨q,hq⟩
      induction q using Quot.ind with
      | _ z =>
        have hiso : Isomorphic z.val M :=
          quot_exact (patch_equivalence (boundary n)) (a := forget z) (b := forget x) (hq.trans hx.symm)
        obtain ⟨e,hf,⟨ht,_⟩ | ⟨ht,_⟩⟩ := hiso
        · left
          exact Subtype.ext (Quot.sound
            (show R z x from ⟨e,hf,ht,map_root hn z.property.2 hM hw e hf ht⟩))
        · right
          exact Subtype.ext (Quot.sound
            (show R z y from ⟨e,hf,ht,map_root hn z.property.2 hN.1 hN.2 e hf ht⟩))
    · have hmem : Equiv.swap (0 : Fin 2) 1 ∈ symm n c ↔ R x y := by
        have eq := congrArg (fun S : Subgroup (Equiv.Perm (Fin 2)) => Equiv.swap 0 1 ∈ S) hs
        exact (Iff.of_eq eq).trans (swap_criterion hn hM hw)
      rw [hmem, Subtype.ext_iff]
      exact ⟨quot_exact (marked_equivalence (fun M => IsPatch (boundary n) M ∧ boundaryWord M M.root = boundary n)) (a := x) (b := y), Quot.sound⟩
  exact Nat.card_congr ((Equiv.sigmaCongrRight fun c => Classical.choice (allFibres c)).trans
    (Equiv.sigmaFiberEquiv F))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma sum_orbit_sizes {m : ℕ} (r : Equiv.Perm (Fin m)) :
    ∑ v ∈ orbits r, v.card = m := by
  classical
  have disj : (orbits r : Set (Finset (Fin m))).PairwiseDisjoint id := by
    intro s hs t ht hn
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ht
    change Disjoint (orbit r d) (orbit r e)
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hn (orbit_eq ((mem_orbit.mp h1).trans (mem_orbit.mp h2).symm))
  have all : (orbits r).biUnion id = Finset.univ := by
    ext x
    simp only [Finset.mem_biUnion,id_eq,Finset.mem_univ,iff_true]
    exact ⟨orbit r x,orbit_mem _ _,orbit_self _ _⟩
  have h := Finset.card_biUnion disj
  rw [all,Finset.card_univ,Fintype.card_fin] at h
  exact h.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma even_size {m : ℕ} (f : Equiv.Perm (Fin m)) (hf : ∀ d, f (f d) = d ∧ f d ≠ d) :
    2 * (m/2) = m := by
  have h := sum_orbit_sizes f
  have paired (v) (hv : v ∈ orbits f) : v.card = 2 := by
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hv
    have hh := (powers_eq f d (m := 2) (n := 0)).mp
      (by rw [pow_two,Equiv.Perm.mul_apply,(hf d).1,pow_zero,Equiv.Perm.one_apply])
    have hd : (orbit f d).card ∣ 2 := Nat.modEq_zero_iff_dvd.mp hh
    have h1 := Finset.one_lt_card.mpr ⟨d,orbit_self f d,f d,
      mem_orbit.mpr (Equiv.Perm.sameCycle_apply_right.mpr Equiv.Perm.SameCycle.rfl), (hf d).2.symm⟩
    have h2 := Nat.le_of_dvd (by omega : 0 < 2) hd
    omega
  rw [Finset.sum_congr rfl paired,Finset.sum_const,smul_eq_mul] at h
  omega

lemma size_defect {m : ℕ} (s : Finset (Finset (Fin m))) (n : ℕ)
    (h : ∀ v ∈ s, v.card = n ∨ v.card = n+1) :
    (∑ v ∈ s, v.card) + (s.filter fun v => v.card = n).card = (n+1)*s.card := by
  have he (v) (hv : v ∈ s) : v.card + (if v.card = n then 1 else 0) = n+1 := by
    rcases h v hv with hv|hv <;> rw [hv] <;> simp
  have hh := Finset.sum_congr rfl he
  rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,smul_eq_mul,mul_comm] at hh
  exact hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma degree_two_count (P : MapData) :
  let core (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6)
  core P →
    ((orbits P.turn).filter (fun v => v.card = 2)).card = (boundaryWord P P.root).count 2 := by
  classical
  intro core hP
  let V2 := (orbits P.turn).filter (fun v => v.card = 2)
  let B2 := (outside P).filter (fun d => degree P d = 2)
  have h1 : V2.card = B2.card := by
    have himg : B2.image (orbit P.turn) = V2 := by
      ext v
      simp only [Finset.mem_image, B2, V2, Finset.mem_filter]
      constructor
      · rintro ⟨d, ⟨_, hd2⟩, rfl⟩
        exact ⟨orbit_mem P.turn d, hd2⟩
      · rintro ⟨hv, hv2⟩
        rcases Finset.mem_image.mp hv with ⟨d, _, rfl⟩
        rcases hP.2.2.2.2.2.2.2.2.1 d with h3 | ⟨_, e, he, hsc⟩
        · change (orbit P.turn d).card = 3 at h3; omega
        · refine ⟨e, ⟨he, ?_⟩, orbit_eq hsc.symm⟩
          rw [degree, ← orbit_eq hsc]; exact hv2
    rw [← himg]
    apply Finset.card_image_of_injOn
    intro d hd e he hde
    have hdt : P.turn.SameCycle d e := mem_orbit.mp (show e ∈ orbit P.turn d by rw [hde]; exact orbit_self _ _)
    have hdf : (face P).SameCycle d e :=
      (mem_orbit.mp (Finset.mem_filter.mp hd).1).symm.trans
        (mem_orbit.mp (Finset.mem_filter.mp he).1)
    exact hP.2.2.2.2.2.2.2.1 d e hdf hdt
  have h2 : B2.card = (boundaryWord P P.root).count 2 := by
    let L := (outside P).card
    have hbij : (Finset.range L).image (fun j => ((face P) ^ j) P.root) = (outside P) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, outside, mem_orbit]
      constructor
      · rintro ⟨j, _, rfl⟩
        exact Equiv.Perm.sameCycle_pow_right.mpr Equiv.Perm.SameCycle.rfl
      · intro hx
        obtain ⟨j, hj, rfl⟩ := pow_exists (face P) hx
        exact ⟨j, hj, rfl⟩
    have hinj : Set.InjOn (fun j => ((face P) ^ j) P.root) (Finset.range L : Set ℕ) := by
      intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      have hmod : i ≡ j [MOD L] := (powers_eq (face P) P.root).mp hij
      rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
      exact hmod
    have hfilt : ((Finset.range L).filter (fun j => degree P (((face P) ^ j) P.root) = 2)).image
        (fun j => ((face P) ^ j) P.root) = B2 := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, B2]
      constructor
      · rintro ⟨j, ⟨hj, hdj⟩, rfl⟩
        refine ⟨?_, hdj⟩
        rw [← hbij]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
      · rintro ⟨hx, hdx⟩
        rw [← hbij] at hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        exact ⟨j, ⟨Finset.mem_range.mp hj, hdx⟩, rfl⟩
    rw [← hfilt, Finset.card_image_of_injOn (hinj.mono (by
      intro j hj; exact Finset.mem_coe.mpr (Finset.mem_filter.mp hj).1))]
    have hcount_map : ∀ (l : List ℕ) (f : ℕ → ℕ),
        (l.map f).count 2 = l.countP (fun j => f j == 2) := by
      intro l f
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.count_cons, List.countP_cons, ih]
    rw [boundaryWord, hcount_map]
    have hnd : (List.range L).Nodup := List.nodup_range
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext j
    simp [beq_iff_eq]
  exact h1.trans h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma side_twos (s : ℕ) : (side s).count 2 = s+1 := by
  induction s with
  | zero => simp [side]
  | succ s ih =>
    simp only [side, List.replicate_succ, List.flatten_cons, List.count_cons,
      List.count_append, List.count_nil, beq_self_eq_true, Nat.reduceBEq,
      ite_true, Bool.false_eq_true, ite_false] at ih ⊢
    omega

lemma side_fold (s w : List ℕ) :
    s.foldl (fun v a => v ++ side a) w = w ++ (s.map side).flatten := by
  induction s generalizing w with
  | nil => simp
  | cons a s ih => rw [List.foldl_cons,ih,List.map_cons,List.flatten_cons,List.append_assoc]

/- Euler counts the pentagons automatically. Neither of the two local
operations has to certify the global defect of the resulting patch. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma pentagon_count (M : MapData) (s : List ℕ) :
  let core (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6)
  core M → boundaryWord M M.root = (s.map side).flatten →
  ((inside M).filter (fun F => F.card = 5)).card + s.length = 6 := by
  intro core h hw
  have euler := h.2.2.2.2.2.2.1
  have even := even_size M.flip h.1
  have V := size_defect (orbits M.turn) 2 (by
    intro v hv
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hv
    rcases h.2.2.2.2.2.2.2.2.1 d with ht | ⟨ht,_⟩
    · exact Or.inr ht
    · exact Or.inl ht)
  rw [sum_orbit_sizes,degree_two_count M h,hw] at V
  have F := size_defect (inside M) 5 h.2.2.2.2.2.2.2.2.2
  have mem : outside M ∈ orbits (face M) := orbit_mem _ _
  have pos := Finset.card_pos.mpr ⟨_,mem⟩
  have hsize : (inside M).card = (orbits (face M)).card - 1 :=
    Finset.card_erase_of_mem mem
  have sum : (outside M).card + ∑ x ∈ inside M, x.card = M.size :=
    (Finset.add_sum_erase _ _ mem).trans (sum_orbit_sizes _)
  have lens (t : List ℕ) : (t.map side).flatten.length = 2*t.sum + t.length ∧
      (t.map side).flatten.count 2 = t.sum + t.length := by
    induction t with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons,List.flatten_cons,List.length_append,List.count_append,
        side_len,side_twos,List.sum_cons,List.length_cons]
      omega
  have hl := congrArg List.length hw
  rw [boundaryWord,List.length_map,List.length_range] at hl
  have ht := lens s
  omega

lemma marked_inclusion (P Q : MapData → Prop) (inc : ∀ M, P M → Q M) :
  let R (M N : MapData) := ∃ g : Fin M.size ≃ Fin N.size,
    (∀ d, g (M.flip d) = N.flip (g d)) ∧ (∀ d, g (M.turn d) = N.turn (g d)) ∧ g M.root = N.root
  let T (B : MapData → Prop) := Quot (fun M N : {U : MapData // B U} => R M.val N.val)
  ∃ f : T P → T Q, Function.Injective f ∧
    (∀ x, R x.out.val (f x).out.val) ∧
    ∀ y : T Q, P y.out.val → ∃ x, f x = y := by
  intro R T
  let L : {M // P M} → {M // Q M} := fun M => ⟨M.val,inc _ M.property⟩
  let f : T P → T Q := Quot.map L (fun _ _ h => h)
  refine ⟨f,?_,?_,?_⟩
  · intro x y
    refine Quot.ind (β := fun x => f x = f y → x = y) (fun X => ?_) x
    refine Quot.ind (β := fun y => f (Quot.mk _ X) = f y → Quot.mk _ X = y) (fun Y => ?_) y
    exact fun h => Quot.sound (quot_exact (marked_equivalence Q) (a := L X) (b := L Y) h)
  · intro x
    have eq : (Quot.mk _ (L x.out) : T Q) = Quot.mk _ (f x).out := by
      change f (Quot.mk _ x.out) = Quot.mk _ (f x).out
      rw [Quot.out_eq,Quot.out_eq]
    exact quot_exact (marked_equivalence Q) eq
  · intro y h
    exact ⟨Quot.mk _ ⟨y.out.val,h⟩,Quot.out_eq y⟩

/- The uniform marked classes J in the two geometric statements have no
explicit defect condition and do not require a rim pentagon. The classes
used in the enumeration coincide with them off the triangle, and contain
every class with at least one hit on the triangle. -/
set_option maxHeartbeats 700000 in
lemma unrestricted_maps :
  let K (s : List ℕ) :=
    let w := s.foldl (fun w a => w ++ side a) []
    Quot (fun P Q : {M : MapData //
      (if s.length = 3 then IsPatch w M else
       (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
       ((inside M).filter (fun F => F.card = 5)).card + s.length = 6)
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let J (s : List ℕ) :=
    let w := (s.map side).flatten
    Quot (fun P Q : {M : MapData //
      ((∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6))
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let hit (s : List ℕ) (x : K s) (p : ℕ) :=
    let w := s.foldl (fun w a => w ++ side a) []
    let pos := 0 :: (List.range w.length).filter fun i => w[i]?.getD 0 == 3
    let M := x.out.val
    (orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root))).card = 5
  let rim (s : List ℕ) (x : J s) (p : ℕ) :=
    let w := (s.map side).flatten
    let pos := 0 :: (List.range w.length).filter fun i => w[i]?.getD 0 == 3
    let M := x.out.val
    (orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root))).card = 5
  ∀ s, ∃ f : K s → J s, Function.Injective f ∧
    (∀ x p, rim s (f x) p ↔ hit s x p) ∧
    ∀ y, s.length ≠ 3 ∨ (∃ p, rim s y p) → ∃ x, f x = y := by
  intro K J hit rim s
  let core (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6)
  let A (k : ℕ) (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
    ((inside M).filter (fun F => F.card = 5)).card + k = 6
  let w := s.foldl (fun w a => w ++ side a) []
  let w' := (s.map side).flatten
  have hw : w = w' := by simp only [w,w',side_fold,List.nil_append]
  let P (M : MapData) := (if s.length = 3 then IsPatch w M else A s.length M) ∧
    boundaryWord M M.root = w
  let Q (M : MapData) := core M ∧ boundaryWord M M.root = w'
  have inc (M) (h : P M) : Q M := by
    refine ⟨?_,h.2.trans hw⟩
    have h0 := h.1
    split_ifs at h0
    · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩ := h0
      exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    · obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_⟩ := h0
      exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  obtain ⟨f,hf,iso,image⟩ := marked_inclusion P Q inc
  refine ⟨f,hf,?_,?_⟩
  · intro x p
    let M := x.out.val
    let N := (f x).out.val
    obtain ⟨e,hf,ht,hr⟩ := iso x
    have he : ∀ d, e (face M d) = face N (e d) := fun d => by
      change e (M.turn (M.flip d)) = N.turn (N.flip (e d))
      rw [ht,hf]
    change e M.root = N.root at hr
    have agree (i : ℕ) :
        (orbit (face N) (N.flip ((face N ^ i) N.root))).card =
          (orbit (face M) (M.flip ((face M ^ i) M.root))).card := by
      rw [send_card e _ _ he,hf,send_pow _ _ _ he,hr]
    let pos (u : List ℕ) := 0 :: (List.range u.length).filter fun j => u[j]?.getD 0 == 3
    change ((orbit (face N) (N.flip ((face N ^ ((pos w')[p]?.getD 0)) N.root))).card = 5) ↔
      (orbit (face M) (M.flip ((face M ^ ((pos w)[p]?.getD 0)) M.root))).card = 5
    rw [hw,agree]
  · intro y hy
    apply image
    let M := y.out.val
    have h : Q M := y.out.property
    have hc := pentagon_count M s h.1 h.2
    have hwM : boundaryWord M M.root = w := h.2.trans hw.symm
    refine ⟨?_,hwM⟩
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h.1
    split_ifs with hl
    · obtain ⟨p,hp⟩ := hy.resolve_left (not_not.mpr hl)
      let pos := 0 :: (List.range w'.length).filter fun j => w'[j]?.getD 0 == 3
      let d := (face M ^ (pos[p]?.getD 0)) M.root
      have hd : d ∈ outside M := forward_mem M _
      have hI : orbit (face M) (M.flip d) ∈ inside M := by
        refine Finset.mem_erase.mpr ⟨?_,orbit_mem _ _⟩
        intro he
        exact opposite_not_out M h8 h9 hd (he ▸ orbit_self _ _)
      have hpent : ((inside M).filter fun F => F.card = 5).card = 3 := by omega
      exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,hpent,
        ⟨d,hd,_,hI,hp,orbit_self _ _⟩, M.root,orbit_self _ _,Or.inl hwM⟩
    · exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,hc⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a197988.R1.H3.lean (via LTS Wiki)
lemma raw_rotation :
  let W (w : List ℕ) :=
    Quot (fun P Q : {M : MapData //
      ((∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6))
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  ∀ u v, Nonempty (W (u ++ v) ≃ W (v ++ u)) := by
  intro W u v
  let core (M : MapData) :=
    (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
    (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
    (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
    (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
    3 ≤ (orbits M.turn).card ∧
    (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
      Relation.ReflTransGen (avoiding M v) d e) ∧
    (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
    (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
    (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
    (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6)
  refine rotate_quotients core ?_ u v
  intro M d hd h
  have hN : outside {M with root := d} = outside M := orbit_eq (mem_orbit.mp hd).symm
  have hI : inside {M with root := d} = inside M := by rw [inside,hN]; rfl
  dsimp only [core]
  rw [hN,hI]
  exact h

lemma keep_clear {X Y : Type} (P : X → ℕ → Prop) (Q : Y → ℕ → Prop) (a : ℕ)
    (e : {x // ¬P x 0} ≃ Y)
    (he : ∀ x q, q ≤ a → (Q (e x) q ↔ P x.val (q+1))) :
    Nonempty ({x // ∀ p, p ≤ a+1 → ¬P x p} ≃ {y // ∀ q, q ≤ a → ¬Q y q}) := by
  let f : {x // ∀ p, p ≤ a+1 → ¬P x p} → {x // ¬P x 0} :=
    fun x => ⟨x.val,x.property 0 (by omega)⟩
  refine ⟨⟨fun x => ⟨e (f x),fun q hq h => x.property _ (by omega : q+1 ≤ a+1)
    ((he (f x) q hq).mp h)⟩, fun y => ⟨(e.symm y.val).val,?_⟩,?_,?_⟩⟩
  · intro p hp
    cases p with
    | zero => exact (e.symm y.val).property
    | succ p =>
      intro h
      have hq : p ≤ a := by omega
      have hh := (he (e.symm y.val) p hq).mpr h
      rw [e.apply_symm_apply] at hh
      exact y.property p hq hh
  · intro x
    apply Subtype.ext
    exact congrArg (fun z : {x // ¬P x 0} => z.val) (e.symm_apply_apply (f x))
  · intro y
    apply Subtype.ext
    exact e.apply_symm_apply y.val

/- After i faces have been removed, side i and a final 3 encode the new
part of the rim. Each ordinary removal shortens the unprocessed side by one.
A four-edge removal finishes the strip and leaves the root on the next side. -/
set_option maxHeartbeats 900000 in
lemma detach_row (single : H2) :
  let J (s : List ℕ) :=
    let w := (s.map side).flatten
    Quot (fun P Q : {M : MapData //
      ((∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6))
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let rim (s : List ℕ) (x : J s) (p : ℕ) :=
    let w := (s.map side).flatten
    let pos := 0 :: (List.range w.length).filter fun i => w[i]?.getD 0 == 3
    let M := x.out.val
    (orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root))).card = 5
  ∀ (a b d : ℕ) (u : List ℕ), 1 ≤ u.length → u.length ≤ 3 → 0 < b → 0 < d →
    let s := a :: b :: (u ++ [d])
    Nonempty ({x : J s // ∀ p, p ≤ a → ¬rim s x p} ≃ J ((a+1) :: (b-1) :: (u ++ [d-1])))
    := by
  intro J rim a b d u hl hu hb hd s
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let W (w : List ℕ) :=
    Quot (fun P Q : {M : MapData //
      ((∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6))
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let E (w : List ℕ) (x : W w) (p : ℕ) :=
    let pos := 0 :: (List.range w.length).filter fun i => w[i]?.getD 0 == 3
    let M := x.out.val
    (orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root))).card = 5
  let clear (w : List ℕ) (t : ℕ) := {x : W w // ∀ q, q ≤ t → ¬E w x q}
  let m := u ++ [d]
  let z := (m.map side).flatten
  let word (t i : ℕ) := side t ++ side (b+1) ++ z ++ side i ++ [3]
  let out (i : ℕ) := side b ++ z ++ side (i+1)
  have len : m.length = u.length + 1 := by simp [m]
  have next (t i : ℕ) : Nonempty (clear (word (t+1) i) (t+1) ≃ clear (word t (i+1)) t) := by
    let l := (b+1) :: (m ++ [i])
    have hlen : l.length = m.length+2 := by simp [l]
    obtain ⟨e,he⟩ := single 2 t l (Or.inl rfl) (by omega) (by omega)
    have h := keep_clear (E _) (E _) t e (he rfl)
    dsimp only [word]
    rw [side_succ i]
    change Nonempty (clear _ (t+1) ≃ clear _ t) at h
    simpa only [l,z,side,List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.map_cons,List.map_append,List.map_nil,List.flatten_append,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil, Nat.reduceSub] using h
  have last (i : ℕ) : Nonempty (clear (word 0 i) 0 ≃ W (out i)) := by
    let l := m ++ [i]
    have hlen : l.length = m.length+1 := by simp [l]
    obtain ⟨e,_⟩ := single 3 b l (Or.inr rfl) (by omega) (by omega)
    have first (w) : Nonempty (clear w 0 ≃ {x : W w // ¬E w x 0}) := by
      refine ⟨Equiv.subtypeEquivRight fun x => ?_⟩
      simp
    have h := (first _).elim fun g => Nonempty.intro (g.trans e)
    let v := (List.replicate b [2,3]).flatten ++ (l.map side).flatten
    change Nonempty (clear _ 0 ≃ W (2 :: (v ++ [2,3]))) at h
    dsimp only [out]
    rw [side_succ i]
    simpa only [word,v,l,z,side,List.replicate_succ,List.replicate_zero,List.flatten_cons,
      List.flatten_nil,List.map_cons,List.map_append,List.map_nil,List.flatten_append,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil, Nat.reduceSub] using h
  have all (t i : ℕ) : Nonempty (clear (word t i) t ≃ W (out (t+i))) := by
    induction t generalizing i with
    | zero => simpa only [zero_add] using last i
    | succ t ih =>
      rw [show t+1+i = t+(i+1) by omega]
      exact ⟨(next t i).some.trans (ih (i+1)).some⟩
  have rot : Nonempty (W (out a) ≃ W (side (a+1) ++ (side b ++ z))) :=
    raw_rotation (side b ++ z) (side (a+1))
  have h : Nonempty (clear (word a 0) a ≃ W (side (a+1) ++ (side b ++ z))) :=
    ⟨(all a 0).some.trans rot.some⟩
  change Nonempty (clear (s.map side).flatten a ≃
    W ((((a+1) :: (b+1-1) :: (u ++ [d+1-1])).map side).flatten))
  simpa only [s,word,z,m,side_succ d,show side 0 = [2] from rfl,Nat.add_sub_cancel,
    List.map_cons,List.map_append,List.map_nil,List.flatten_append,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using h

lemma cut_length :
  let cut (s : List ℕ) (p : ℕ) :=
    (s.foldr (fun a (t : List ℕ × (ℕ → List ℕ)) =>
      (a :: t.1, fun i => if i < a then i :: (a-i) :: t.1 else a :: t.2 (i-a)))
      ([], fun _ => [])).2 p
  ∀ s p, p < s.sum → (cut s p).length = s.length+1 := by
  intro cut
  let recursor := fun (a : ℕ) (t : List ℕ × (ℕ → List ℕ)) =>
    (a :: t.1, fun i => if i < a then i :: (a-i) :: t.1 else a :: t.2 (i-a))
  have left (s : List ℕ) : (s.foldr recursor ([],fun _ => [])).1 = s := by
    induction s with
    | nil => rfl
    | cons a t ih => exact congrArg (a :: ·) ih
  intro s
  induction s with
  | nil => simp
  | cons a t ih =>
    intro p hp
    have eq : cut (a::t) p = if p < a then p :: (a-p) :: t else a :: cut t (p-a) := by
      change (if p < a then p :: (a-p) :: (t.foldr recursor ([],fun _ => [])).1 else
        a :: cut t (p-a)) = _
      rw [left]
    rw [List.sum_cons] at hp
    rw [eq]
    split
    · rfl
    · rw [List.length_cons,ih _ (by omega)]; rfl

lemma restrict_equiv {X Y : Type} (f : X → Y) (h : Function.Injective f)
    (P : X → Prop) (Q : Y → Prop) (congr : ∀ x, Q (f x) ↔ P x)
    (onto : ∀ y, Q y → ∃ x, f x = y) :
    ∃ e : {x // P x} ≃ {y // Q y}, ∀ x, (e x).val = f x.val := by
  let g : {x // P x} → {y // Q y} := fun x => ⟨f x.val,(congr _).mpr x.property⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y he
      exact Subtype.ext (h (congrArg Subtype.val he))
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := onto y hy
      exact ⟨⟨x,(congr x).mp hy⟩,rfl⟩
  exact ⟨Equiv.ofBijective g bij,fun _ => rfl⟩

set_option maxHeartbeats 700000 in
lemma restricted_operations (promote : H1) (single : H2) :
  let K (s : List ℕ) :=
    let w := s.foldl (fun w a => w ++ side a) []
    Quot (fun P Q : {M : MapData //
      (if s.length = 3 then IsPatch w M else
       (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
       ((inside M).filter (fun F => F.card = 5)).card + s.length = 6)
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let hit (s : List ℕ) (x : K s) (p : ℕ) :=
    let w := s.foldl (fun w a => w ++ side a) []
    let pos := 0 :: (List.range w.length).filter fun i => w[i]?.getD 0 == 3
    let M := x.out.val
    (orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root))).card = 5
  let cut (s : List ℕ) (p : ℕ) :=
    (s.foldr (fun a (t : List ℕ × (ℕ → List ℕ)) =>
      (a :: t.1, fun i => if i < a then i :: (a-i) :: t.1 else a :: t.2 (i-a)))
      ([], fun _ => [])).2 p
  (∀ s p, 3 ≤ s.length → s.length ≤ 5 → p < s.sum →
    ∃ e : {x : K s // hit s x p} ≃ {y : K (cut s p) // ¬hit (cut s p) y p},
      ∀ x q, q < s.sum → q ≠ p → (hit (cut s p) (e x).1 q ↔ hit s x.1 q)) ∧
  ∀ (a b d : ℕ) (u : List ℕ), 1 ≤ u.length → u.length ≤ 3 → 0 < b → 0 < d →
    let s := a :: b :: (u ++ [d])
    Nonempty ({x : K s // ∀ p, p ≤ a → ¬hit s x p} ≃ K ((a+1) :: (b-1) :: (u ++ [d-1])))
    := by
  intro K hit cut
  let J (s : List ℕ) :=
    let w := (s.map side).flatten
    Quot (fun P Q : {M : MapData //
      ((∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6))
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let rim (s : List ℕ) (x : J s) (p : ℕ) :=
    let w := (s.map side).flatten
    let pos := 0 :: (List.range w.length).filter fun i => w[i]?.getD 0 == 3
    let M := x.out.val
    (orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root))).card = 5
  have strip := detach_row single
  choose f inj comp onto using unrestricted_maps
  have compat (s) (x : K s) (p) : rim s (f s x) p ↔ hit s x p := comp s x p
  constructor
  · intro s p h3 h5 hp
    obtain ⟨e,he⟩ := restrict_equiv (f s) (inj s) (fun x => hit s x p) (fun y => rim s y p)
      (fun x => compat s x p) (fun y hy => onto s y (Or.inr ⟨p,hy⟩))
    have hn : (cut s p).length ≠ 3 := by rw [cut_length s p hp]; omega
    obtain ⟨v,hv⟩ := restrict_equiv (f (cut s p)) (inj (cut s p))
      (fun x => ¬hit _ x p) (fun y => ¬rim _ y p)
      (fun x => not_congr (compat _ x p)) (fun y _ => onto _ y (Or.inl hn))
    obtain ⟨u,hu⟩ := promote s p h3 h5 hp
    let g := e.trans (u.trans v.symm)
    refine ⟨g,?_⟩
    intro x q hq hne
    have eq : f (cut s p) (g x).val = (u (e x)).val :=
      (hv _).symm.trans (congrArg Subtype.val (v.apply_symm_apply _))
    change hit _ (g x).val q ↔ _
    have hu' : rim (cut s p) (u (e x)).val q ↔ rim s (e x).val q := hu _ _ hq hne
    rw [← compat (cut s p) _ q, eq, hu', he, compat]
  · intro a b d u hl hu hb hd s
    let t := (a+1) :: (b-1) :: (u ++ [d-1])
    have hS : s.length ≠ 3 := by simp only [s,List.length_append,List.length_cons,List.length_nil]; omega
    have hT : t.length ≠ 3 := by simp only [t,List.length_append,List.length_cons,List.length_nil]; omega
    obtain ⟨e,_⟩ := restrict_equiv (f s) (inj s)
      (fun x => ∀ p, p ≤ a → ¬hit _ x p) (fun y => ∀ p, p ≤ a → ¬rim _ y p)
      (fun x => by simp only [compat]) (fun y _ => onto s y (Or.inl hS))
    let v := Equiv.ofBijective (f t) ⟨inj t,fun y => onto t y (Or.inl hT)⟩
    obtain ⟨w⟩ := strip a b d u hl hu hb hd
    exact ⟨e.trans (w.trans v.symm)⟩

/- The specialized closing tests for two and three ordered cuts. Repetitions
are included. This also excludes a second pentagon at a site just split. -/
set_option maxHeartbeats 3500000 in
lemma shape_tests (K : List ℕ → Type)
    (pent : ∀ a b c d e, 0 < a+b+c+d+e → Subsingleton (K [a,b,c,d,e]) ∧
      (Nonempty (K [a,b,c,d,e]) ↔ a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c))
    (flat : ∀ a b c d e f, 0 < a+b+c+d+e+f → (Nonempty (K [a,b,c,d,e,f]) ↔ a+f = c+d ∧ b+c = e+f))
    (n : ℕ) (hn : 0 < n) :
  let cut (s : List ℕ) (p : ℕ) :=
    (s.foldr (fun a (t : List ℕ × (ℕ → List ℕ)) =>
      (a :: t.1, fun i => if i < a then i :: (a-i) :: t.1 else a :: t.2 (i-a)))
      ([], fun _ => [])).2 p
  let Y p := cut [n,n+1,n+1] p
  let Z p q := cut (Y p) q
  (∀ p, p < 3*n+2 → (Y p).length = 4 ∧ (Y p).sum = 3*n+2) ∧
  (∀ p q, p ≤ q → q < 3*n+2 →
     (Z p q).length = 5 ∧ (Z p q).sum = 3*n+2 ∧ Subsingleton (K (Z p q)) ∧
     (Nonempty (K (Z p q)) ↔
       if p ≤ n then p+n+1 ≤ q ∧ q ≤ p+2*n+1 else p+n ≤ q)) ∧
  (∀ p q r, p ≤ q → q ≤ r → r < 3*n+2 →
      (cut (Z p q) r).length = 6 ∧
      (Nonempty (K (cut (Z p q) r)) ↔ p ≤ n ∧ q = p+n+1 ∧ r = p+2*n+1)) := by
  intro cut Y Z
  have c₁ (p : ℕ) (hp : p < 3*n+2) :
      Y p = if p < n then [p,n-p,n+1,n+1] else
        if p < 2*n+1 then [n,p-n,2*n+1-p,n+1] else [n,n+1,p-(2*n+1),3*n+2-p] := by
    simp only [Y, cut, List.foldr_cons, List.foldr_nil]
    split_ifs <;> first | omega | (simp only [List.cons.injEq, true_and, and_true] <;> (repeat' apply And.intro) <;> omega)
  have c₂ (p q : ℕ) (hp : p ≤ q) (hq : q < 3*n+2) :
      Z p q =
        if q < n then [p,q-p,n-q,n+1,n+1] else
        if q < 2*n+1 then
          if p < n then [p,n-p,q-n,2*n+1-q,n+1] else
            [n,p-n,q-p,2*n+1-q,n+1]
        else if p < n then [p,n-p,n+1,q-(2*n+1),3*n+2-q] else
          if p < 2*n+1 then [n,p-n,2*n+1-p,q-(2*n+1),3*n+2-q] else
            [n,n+1,p-(2*n+1),q-p,3*n+2-q] := by
    dsimp only [Z]
    rw [c₁ p (by omega)]
    split_ifs <;> try omega
    all_goals
      simp only [cut, List.foldr_cons, List.foldr_nil]
      split_ifs <;> first | omega | (simp only [List.cons.injEq, true_and, and_true] ; (repeat' apply And.intro) <;> omega)
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [c₁ p hp]
    split_ifs <;> simp <;> omega
  · intro p q hp hq
    rw [c₂ p q hp hq]
    split_ifs <;>
      refine ⟨rfl, by simp; omega, (pent _ _ _ _ _ (by omega)).1, ?_⟩ <;>
      refine Iff.trans (pent _ _ _ _ _ (by omega)).2 ?_ <;> omega
  · intro p q r hp hq hr
    rw [c₂ p q hp (by omega)]
    split_ifs <;> simp only [cut, List.foldr_cons, List.foldr_nil]
    all_goals
      split_ifs <;> first | omega | (refine ⟨rfl, ?_⟩; rw [flat] <;> omega)

/- The maps counted at p which are also counted later correspond to a
half-open interval. If p ≤ n, its missing right endpoint corresponds to the
same map as its left endpoint, by the three-site closing test. -/
lemma overlap {X : Type} [Finite X] (E : X → ℕ → Prop)
    (n : ℕ) (hn : 0 < n)
    (two : ∀ p q, p < q → q < 3*n+2 →
      ((∃ x, E x p ∧ E x q) ↔ (if p ≤ n then p+n+1 ≤ q ∧ q ≤ p+2*n+1 else p+n ≤ q)))
    (uniq : ∀ p q, p < q → q < 3*n+2 → ∀ x y, E x p → E x q → E y p → E y q → x = y)
    (three : ∀ p q r, p < q → q < r → r < 3*n+2 →
      ((∃ x, E x p ∧ E x q ∧ E x r) ↔ p ≤ n ∧ q = p+n+1 ∧ r = p+2*n+1))
    (p : ℕ) (hp : p < 3*n+2) :
    Nat.card {x // E x p ∧ ∃ q, p < q ∧ q < 3*n+2 ∧ E x q} =
      if p ≤ n then n else 2*n+2-p := by
  classical
  let _ := Fintype.ofFinite X
  let l := if p ≤ n then p+n+1 else p+n
  let u := if p ≤ n then p+2*n+1 else 3*n+2
  let I := Finset.Ico l u
  have bounds (q : ℕ) (h : q ∈ I) :
      p < q ∧ q < 3*n+2 ∧ (if p ≤ n then p+n+1 ≤ q ∧ q ≤ p+2*n+1 else p+n ≤ q) := by
    rw [Finset.mem_Ico] at h
    dsimp only [l, u] at h
    split_ifs at * <;> omega
  have existsPair (q : ℕ) (h : q ∈ I) : ∃ x, E x p ∧ E x q := by
    obtain ⟨hlt, hq, htest⟩ := bounds q h
    exact (two p q hlt hq).mpr htest
  choose f hf using existsPair
  have agree (q r : ℕ) (hq : q ∈ I) (hr : r ∈ I) (h : f q hq = f r hr) : ¬ q < r := by
    intro hqr
    have hq' := (bounds q hq).1
    have hr' := (bounds r hr).2.1
    have ha := (three p q r hq' hqr hr').mp
      ⟨f q hq, (hf q hq).1, (hf q hq).2, h.symm ▸ (hf r hr).2⟩
    rw [Finset.mem_Ico] at hr
    dsimp only [u] at hr
    rw [if_pos ha.1] at hr
    omega
  have cover (x : X) (hx : E x p) (q : ℕ) (hlt : p < q) (hq : q < 3*n+2) (he : E x q) :
      ∃ r, ∃ hr : r ∈ I, f r hr = x := by
    have htest := (two p q hlt hq).mp
      ⟨x, hx, he⟩
    by_cases hi : q ∈ I
    · exact ⟨q, hi, uniq p q hlt hq _ _ (hf q hi).1 (hf q hi).2 hx he⟩
    rw [Finset.mem_Ico] at hi
    dsimp only [l, u] at hi
    have hlast : p ≤ n ∧ q = p+2*n+1 := by split_ifs at * <;> omega
    have hl : p+n+1 ∈ I := by
      rw [Finset.mem_Ico]
      dsimp only [l, u]
      rw [if_pos hlast.1, if_pos hlast.1]
      omega
    obtain ⟨y, hy, hy', hyq⟩ := (three p (p+n+1) q (by omega) (by omega) hq).mpr
      ⟨hlast.1, rfl, hlast.2⟩
    have hyx := uniq p q hlt hq y x hy hyq hx he
    exact ⟨p+n+1, hl, (uniq p (p+n+1) (by omega) (by omega) _ _
      (hf _ hl).1 (hf _ hl).2 hy hy').trans hyx⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hc : I.card = if p ≤ n then n else 2*n+2-p := by
    simp only [I, Nat.card_Ico, l, u]
    split_ifs <;> omega
  rw [← hc]
  symm
  apply Finset.card_bij f
  · intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf q hq).1, q,
      (bounds q hq).1, (bounds q hq).2.1, (hf q hq).2⟩
  · intro q hq r hr h
    exact le_antisymm (le_of_not_gt (agree r q hr hq h.symm)) (le_of_not_gt (agree q r hq hr h))
  · intro x hx
    obtain ⟨_, h, q, hlt, hq, he⟩ := Finset.mem_filter.mp hx
    exact cover x h q hlt hq he

/-- Sum by last occupied site, keeping the equality in the integers. -/
lemma union_count {X : Type} (N : ℕ) (E : X → ℕ → Prop)
    (cov : ∀ x, ∃ p, p < N ∧ E x p)
    (fin : ∀ p, p < N → Finite {x // E x p})
    (R : ℕ → ℕ)
    (rem : Finite X → ∀ p, p < N →
      Nat.card {x // E x p ∧ ∃ q, p < q ∧ q < N ∧ E x q} = R p) :
    (Nat.card X : ℤ) = ∑ p ∈ Finset.range N, ((Nat.card {x // E x p} : ℤ) - R p) := by
  classical
  have : ∀ p : Fin N, Finite {x // E x p.val} := fun p => fin p.val p.isLt
  have : Finite X := by
    apply Finite.of_surjective (fun v : Σ p : Fin N, {x // E x p.val} => v.2.1)
    intro x
    obtain ⟨p, hp, he⟩ := cov x
    exact ⟨⟨⟨p,hp⟩,x,he⟩,rfl⟩
  let := Fintype.ofFinite X
  let U (p : ℕ) := Finset.univ.filter fun x => ∃ q, p ≤ q ∧ q < N ∧ E x q
  have h0 : U 0 = Finset.univ := by
    ext x
    obtain ⟨p, hp, he⟩ := cov x
    exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, Nat.zero_le p, hp, he⟩)
      (Finset.mem_univ _)
  have hN : U N = ∅ := by
    ext x
    simp only [U, Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_,q,hq,hq',_⟩
    omega
  have step (p : ℕ) (hp : p < N) :
      (Nat.card {x // E x p} : ℤ) - R p = ((U p).card : ℤ) - (U (p+1)).card := by
    let A := Finset.univ.filter fun x => E x p
    have hu : A ∪ U (p+1) = U p := by
      ext x
      simp only [A, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (ha | ⟨q,hq,hqN,hx⟩)
        · exact ⟨p,le_rfl,hp,ha⟩
        · exact ⟨q,by omega,hqN,hx⟩
      · rintro ⟨q,hq,hqN,hx⟩
        rcases eq_or_lt_of_le hq with h | h
        · exact Or.inl (h.symm ▸ hx)
        · exact Or.inr ⟨q,h,hqN,hx⟩
    have hi : (A ∩ U (p+1)).card = R p := by
      rw [← rem (by infer_instance) p hp, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext
      simp only [A, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have card := Finset.card_union_add_card_inter A (U (p+1))
    rw [hu, hi] at card
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    change (A.card : ℤ) - _ = _
    omega
  rw [Finset.sum_congr rfl (fun p hp => step p (Finset.mem_range.mp hp)),
    Finset.sum_range_sub' (fun p => ((U p).card : ℤ)), h0, hN]
  simp [Nat.card_eq_fintype_card]

/- Each of the two long sides contributes a block of n indices. Their
common corner is the singleton at 2*n+1. -/
lemma blocks (f : ℕ → ℤ) (n : ℕ) :
    ∑ p ∈ Finset.range (3*n+2), f p =
      f 0 + f (2*n+1) + ∑ k ∈ Finset.range n,
        (f (k+1) + f (n+(k+1)) + f (3*n+2-(k+1))) := by
  have h : (∑ k ∈ Finset.range n, f (2*n+2+k)) =
      ∑ k ∈ Finset.range n, f (3*n+2-(k+1)) := by
    rw [← Finset.sum_range_reflect (fun k => f (2*n+2+k)) n]
    exact Finset.sum_congr rfl fun k hk => congrArg f (by have := Finset.mem_range.mp hk; omega)
  conv_lhs => rw [show 3*n+2 = (2*n+2)+n by omega, Finset.sum_range_add, h]
  conv_lhs =>
    lhs
    rw [Finset.sum_range_succ]
    lhs
    rw [show 2*n+1 = n+1+n by omega, Finset.sum_range_add, Finset.sum_range_succ']
  simp only [Finset.sum_add_distrib]
  have he : (∑ k ∈ Finset.range n, f (n+1+k)) = ∑ k ∈ Finset.range n, f (n+(k+1)) :=
    Finset.sum_congr rfl fun k _ => congrArg f (by omega)
  rw [he]
  abel

/- Telescoping the three intervals together. The floor term changes exactly
when n+k+1 is a multiple of three. -/
set_option maxHeartbeats 800000 in
lemma sum_value (n : ℕ) (hn : 0 < n) (C : ℕ → ℕ)
    (count : ∀ p, p < 3*n+2 →
      let i := if p ≤ n then p else if p ≤ 2*n+1 then p-n else 3*n+2-p
      let a := if p ≤ n then n else n+3
      6 * C p = n*(n+3) + 2*i*(a-i) + (if (n+i)%3 = 0 then 0 else 2)) :
    3 * (∑ p ∈ Finset.range (3*n+2),
      ((C p : ℤ) - (if p ≤ n then n else 2*n+2-p : ℕ))) =
        2*(n:ℤ)*(n+1)^2 + (if n%3 = 1 then 1 else 0) := by
  let D (k : ℕ) : ℤ := if k%3 = 0 then 0 else 2
  let F (p : ℕ) : ℤ := 6 * ((C p : ℤ) - (if p ≤ n then n else 2*n+2-p : ℕ))
  let G (k : ℕ) : ℤ :=
    (k:ℤ)*(3*(n:ℤ)^2-3*n-12) + 3*k*(k+1)*(n+3) - k*(k+1)*(2*k+1)
      + 6*k - 6*(((n+k)/3 : ℕ) : ℤ)
  have formula (p : ℕ) (hp : p < 3*n+2) :
      let i := if p ≤ n then p else if p ≤ 2*n+1 then p-n else 3*n+2-p
      let a := if p ≤ n then n else n+3
      let b := if p ≤ n then n else 2*n+2-p
      F p = (n:ℤ)*(n+3) + 2*i*((a:ℤ)-i) + D (n+i) - 6*b := by
    intro i a b
    have hi : i ≤ a := by dsimp [i,a]; split_ifs <;> omega
    have H : 6 * C p = n*(n+3) + 2*i*(a-i) + (if (n+i)%3 = 0 then 0 else 2) := count p hp
    change 6 * ((C p : ℤ) - b) = _
    rw [mul_sub]
    congr 1
    have h := congrArg (fun t : ℕ => (t : ℤ)) H
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hi, Nat.cast_ite,
      Nat.cast_zero] at h
    exact h
  have step (k : ℕ) (hk : k < n) :
      F (k+1) + F (n+(k+1)) + F (3*n+2-(k+1)) = G (k+1) - G k := by
    rw [formula _ (by omega), formula _ (by omega), formula _ (by omega)]
    simp only [if_pos (show k+1 ≤ n by omega), if_neg (show ¬ n+(k+1) ≤ n by omega),
      if_pos (show n+(k+1) ≤ 2*n+1 by omega),
      if_neg (show ¬3*n+2-(k+1) ≤ n by omega),
      if_neg (show ¬3*n+2-(k+1) ≤ 2*n+1 by omega),
      show n+(k+1)-n = k+1 by omega, show 3*n+2-(3*n+2-(k+1)) = k+1 by omega,
      show 2*n+2-(n+(k+1)) = n+1-k by omega,
      show 2*n+2-(3*n+2-(k+1)) = 0 by omega]
    have hmod : D (n+(k+1)) =
        2 - 2*((((n+(k+1))/3 : ℕ) : ℤ) - (((n+k)/3 : ℕ) : ℤ)) := by
      dsimp only [D]; split <;> omega
    rw [hmod]
    simp only [G, Nat.cast_sub (show k ≤ n+1 by omega), Nat.cast_add,
      Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    ring
  have ends : F 0 + F (2*n+1) =
      2*(n:ℤ)*(n+3) - 2*(n+1) + D n + D (2*n+1) := by
    rw [formula _ (by omega), formula _ (by omega)]
    simp only [if_pos (Nat.zero_le n), if_neg (show ¬2*n+1 ≤ n by omega),
      if_pos (le_refl (2*n+1)), show 2*n+1-n = n+1 by omega,
      show 2*n+2-(2*n+1) = 1 by omega, show n+(n+1) = 2*n+1 by omega,
      add_zero, Nat.cast_ofNat, Nat.cast_one, Nat.cast_add, Nat.cast_zero]
    ring
  have allF : ∑ p ∈ Finset.range (3*n+2), F p =
      2 * (2*(n:ℤ)*(n+1)^2 + (if n%3 = 1 then 1 else 0)) := by
    rw [blocks, ends, Finset.sum_congr rfl (fun k hk => step k (Finset.mem_range.mp hk)),
      Finset.sum_range_sub G]
    simp only [G, Nat.cast_zero, add_zero]
    have hmod : D n + D (2*n+1) + 2*n -
        6*((((n+n)/3 : ℕ) : ℤ) - ((n/3 : ℕ) : ℤ)) =
        2 + 2*(if n%3 = 1 then 1 else 0) := by
      dsimp only [D]; split_ifs <;> omega
    linear_combination hmod
  dsimp only [F] at allF
  rw [← Finset.mul_sum] at allF
  omega

/-- If the split site cannot itself be pentagonal, the codomain restriction
on a promotion disappears. -/
lemma all_targets {X Y : Type} {A : X → Prop} {B : Y → Prop} {R : X → ℕ → Prop}
    {S : Y → ℕ → Prop} {N p : ℕ}
    (h : ∃ e : {x // A x} ≃ {y // ¬ B y},
      ∀ x q, q < N → q ≠ p → (S (e x).1 q ↔ R x.1 q))
    (no : ∀ y, ¬ B y) :
    ∃ e : {x // A x} ≃ Y, ∀ x q, q < N → q ≠ p → (S (e x) q ↔ R x.1 q) := by
  obtain ⟨e,he⟩ := h
  let u : {y // ¬ B y} ≃ Y :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y,no y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e.trans u, he⟩

/- Promote at the first site and then at the second. The impossibility
of double cuts follows from the closing criteria, so both intermediate
codomains are unrestricted. -/
set_option maxHeartbeats 1600000 in
lemma enumeration (K : List ℕ → Type) (hit : ∀ s, K s → ℕ → Prop)
    (pent : ∀ a b c d e, 0 < a+b+c+d+e → Subsingleton (K [a,b,c,d,e]) ∧
      (Nonempty (K [a,b,c,d,e]) ↔ a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c))
    (flat : ∀ a b c d e f, 0 < a+b+c+d+e+f → (Nonempty (K [a,b,c,d,e,f]) ↔ a+f = c+d ∧ b+c = e+f))
    (empty : ∀ s, s.length = 6 → ∀ x p, ¬hit s x p)
    (n : ℕ) (hn : 0 < n)
    (cov : ∀ x, ∃ p, p < 3*n+2 ∧ hit [n,n+1,n+1] x p) :
  let cut (s : List ℕ) (p : ℕ) :=
    (s.foldr (fun a (t : List ℕ × (ℕ → List ℕ)) =>
      (a :: t.1, fun i => if i < a then i :: (a-i) :: t.1 else a :: t.2 (i-a)))
      ([], fun _ => [])).2 p
  (∀ s p, 3 ≤ s.length → s.length ≤ 5 → p < s.sum →
    ∃ e : {x : K s // hit s x p} ≃ {y : K (cut s p) // ¬hit (cut s p) y p},
      ∀ x q, q < s.sum → q ≠ p → (hit (cut s p) (e x).1 q ↔ hit s x.1 q)) →
  (∀ p, p < 3*n+2 →
    let i := if p ≤ n then p else if p ≤ 2*n+1 then p-n else 3*n+2-p
    let a := if p ≤ n then n else n+3
    6 * Nat.card (K (cut [n,n+1,n+1] p)) =
      n*(n+3) + 2*i*(a-i) + (if (n+i)%3 = 0 then 0 else 2)) →
  3 * (Nat.card (K [n,n+1,n+1]) : ℤ) =
    2 * (n : ℤ) * (n+1)^2 + (if n%3 = 1 then 1 else 0) := by
  classical
  intro cut prom count
  let T := [n,n+1,n+1]
  let N := 3*n+2
  let Y p := cut T p
  let Z p q := cut (Y p) q
  have ts : T.sum = N := by simp [T,N]; omega
  obtain ⟨hY,hZ,hW⟩ := shape_tests K pent flat n hn
  have first (p : ℕ) (hp : p < N) :
      ∃ e : {x : K T // hit T x p} ≃ K (Y p),
        ∀ x q, q < N → q ≠ p → (hit (Y p) (e x) q ↔ hit T x.1 q) := by
    have h := prom T p (by simp [T]) (by simp [T]) (by rwa [ts])
    rw [ts] at h
    apply all_targets h
    intro y hy
    have hl : (Y p).length = 4 := (hY p hp).1
    have hs : (Y p).sum = N := (hY p hp).2
    obtain ⟨e, _⟩ := prom (Y p) p (by omega)
      (by omega) (by omega)
    have bad := (hZ p p le_rfl hp).2.2.2.mp ⟨(e ⟨y,hy⟩).1⟩
    split_ifs at bad <;> omega
  have second (p q : ℕ) (hpq : p < q) (hq : q < N) :
      ∃ e : {y : K (Y p) // hit (Y p) y q} ≃ K (Z p q),
        ∀ y r, r < N → r ≠ q → (hit (Z p q) (e y) r ↔ hit (Y p) y.1 r) := by
    have hp : p < N := by omega
    have hl : (Y p).length = 4 := (hY p hp).1
    have hs : (Y p).sum = N := (hY p hp).2
    have h := prom (Y p) q (by omega) (by omega) (by omega)
    rw [hs] at h
    apply all_targets h
    intro z hz
    have hl' : (Z p q).length = 5 := (hZ p q hpq.le hq).1
    have hs' : (Z p q).sum = N := (hZ p q hpq.le hq).2.1
    obtain ⟨e,_⟩ := prom (Z p q) q (by omega) (by omega) (by omega)
    have bad := (hW p q q hpq.le le_rfl hq).2.mp ⟨(e ⟨z,hz⟩).1⟩
    omega
  have pairs (p q : ℕ) (hpq : p < q) (hq : q < N) :
      ∃ e : {x : K T // hit T x p ∧ hit T x q} ≃ K (Z p q),
        ∀ x r, q < r → r < N → (hit (Z p q) (e x) r ↔ hit T x.1 r) := by
    obtain ⟨e,he⟩ := first p (by omega)
    obtain ⟨f,hf⟩ := second p q hpq hq
    let u : {x : K T // hit T x p ∧ hit T x q} ≃
        {y : K (Y p) // hit (Y p) y q} :=
      { toFun := fun x => ⟨e ⟨x.1,x.2.1⟩, (he _ q hq hpq.ne').mpr x.2.2⟩
        invFun := fun y => ⟨(e.symm y.1).1, (e.symm y.1).2,
          (he (e.symm y.1) q hq hpq.ne').mp (by rw [e.apply_symm_apply]; exact y.2)⟩
        left_inv := fun x => Subtype.ext (congrArg (fun z : {x : K T // hit T x p} => z.1) (e.symm_apply_apply ⟨x.1,x.2.1⟩))
        right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
    refine ⟨u.trans f, fun x r hqr hr => ?_⟩
    exact (hf (u x) r hr hqr.ne').trans
      (he ⟨x.1,x.2.1⟩ r hr (by omega))
  have two (p q : ℕ) (hpq : p < q) (hq : q < N) :
      (∃ x, hit T x p ∧ hit T x q) ↔
        if p ≤ n then p+n+1 ≤ q ∧ q ≤ p+2*n+1 else p+n ≤ q := by
    obtain ⟨e,_⟩ := pairs p q hpq hq
    rw [← (hZ p q hpq.le hq).2.2.2]
    exact nonempty_subtype.symm.trans e.nonempty_congr
  have uniq (p q : ℕ) (hpq : p < q) (hq : q < N) (x y : K T)
      (xp : hit T x p) (xq : hit T x q) (yp : hit T y p) (yq : hit T y q) : x = y := by
    obtain ⟨e,_⟩ := pairs p q hpq hq
    exact congrArg Subtype.val (e.injective
      ((hZ p q hpq.le hq).2.2.1.elim (e ⟨x,xp,xq⟩) (e ⟨y,yp,yq⟩)))
  have three (p q r : ℕ) (hpq : p < q) (hqr : q < r) (hr : r < N) :
      (∃ x, hit T x p ∧ hit T x q ∧ hit T x r) ↔
        p ≤ n ∧ q = p+n+1 ∧ r = p+2*n+1 := by
    obtain ⟨e,he⟩ := pairs p q hpq (by omega)
    obtain ⟨hw, iffW⟩ := hW p q r hpq.le hqr.le hr
    have hz : (Z p q).length = 5 := (hZ p q hpq.le (by omega)).1
    have hs : (Z p q).sum = N := (hZ p q hpq.le (by omega)).2.1
    obtain ⟨f,_⟩ := prom (Z p q) r (by omega) (by omega) (by omega)
    rw [← iffW]
    constructor
    · rintro ⟨x,hp,hq,hxr⟩
      let z : {x : K T // hit T x p ∧ hit T x q} := ⟨x,hp,hq⟩
      exact ⟨(f ⟨e z, (he z r hqr hr).mpr hxr⟩).1⟩
    · rintro ⟨w⟩
      let z := f.symm ⟨w,empty _ hw w r⟩
      let x := e.symm z.1
      refine ⟨x.1, x.2.1, x.2.2, (he x r hqr hr).mp ?_⟩
      dsimp only [x]; rw [e.apply_symm_apply]; exact z.2
  have count' (p : ℕ) (hp : p < N) :
      let i := if p ≤ n then p else if p ≤ 2*n+1 then p-n else 3*n+2-p
      let a := if p ≤ n then n else n+3
      6 * Nat.card {x : K T // hit T x p} =
        n*(n+3) + 2*i*(a-i) + (if (n+i)%3 = 0 then 0 else 2) := by
    obtain ⟨e,_⟩ := first p hp
    rw [Nat.card_congr e]
    exact count p hp
  have fin (p : ℕ) (hp : p < N) : Finite {x : K T // hit T x p} := by
    have hc := count' p hp
    have hp' := Nat.mul_pos hn (show 0 < n+3 by omega)
    exact (Nat.card_pos_iff.mp (show 0 < Nat.card {x : K T // hit T x p} by omega)).2
  exact (congrArg (fun v : ℤ => 3*v)
    (union_count N (hit T) cov fin (fun p => if p ≤ n then n else 2*n+2-p)
      (fun _ p hp => overlap (hit T) n hn two uniq three p hp))).trans
        (sum_value n hn (fun p => Nat.card {x : K T // hit T x p}) count')

/- The cubic part has fourth difference zero and the remaining term has
period three. The constant coefficient is set to zero. -/
lemma marked_series (m : ℕ → ℕ)
    (h : ∀ n : ℕ, 3*(m n:ℤ) = 2*(n:ℤ)*(n+1)^2 + if n%3=1 then 1 else 0) :
    (PowerSeries.mk fun n : ℕ => if n=0 then 0 else (m n : ℚ)) *
      ((1-X)^4*(1+X+X^2)) = X*(X^3+5*X^2+3*X+3) := by
  have hv (n : ℕ) : 3 * (m n : ℚ) =
      2 * (n:ℚ) * (n+1)^2 + if n%3 = 1 then 1 else 0 := by
    have hh := h n
    split_ifs at * <;> exact_mod_cast hh
  have recM (n : ℕ) : (m (n+6) : ℚ) - 3*m (n+5) + 3*m (n+4) - 2*m (n+3)
      + 3*m (n+2) - 3*m (n+1) + m n = 0 := by
    have step (k : ℕ) : (m (k+3):ℚ) - m k =
        (2 * ((k:ℚ)+3) * (k+4)^2 - 2 * k * (k+1)^2) / 3 := by
      have hk := hv (k+3)
      rw [Nat.add_mod_right, Nat.cast_add, Nat.cast_ofNat] at hk
      linear_combination hk / 3 - hv k / 3
    have e₁ := step (n+1)
    have e₂ := step (n+2)
    have e₃ := step (n+3)
    push_cast at e₁ e₂ e₃
    linear_combination e₃ - 3 * e₂ + 3 * e₁ - step n
  let F : PowerSeries ℚ := PowerSeries.mk fun n => if n=0 then 0 else (m n : ℚ)
  have c (j : ℕ) : coeff j F = (m j : ℚ) := by
    simp only [F, coeff_mk]
    split
    · subst j
      have h0 := hv 0
      norm_num at h0
      simp [h0]
    · rfl
  have c1 (j : ℕ) : coeff j (F*X) = if 1 ≤ j then coeff (j-1) F else 0 := by
    simpa using coeff_mul_X_pow' F 1 j
  have den : F*((1-X)^4*(1+X+X^2)) =
      F - (3:ℕ) • (F*X) + (3:ℕ) • (F*X^2) - (2:ℕ) • (F*X^3)
        + (3:ℕ) • (F*X^4) - (3:ℕ) • (F*X^5) + F*X^6 := by
    simp [nsmul_eq_mul]; ring
  have num : (X*(X^3+5*X^2+3*X+3) : PowerSeries ℚ) =
      (3:ℕ) • X + (3:ℕ) • X^2 + (5:ℕ) • X^3 + X^4 := by
    simp [nsmul_eq_mul]; ring
  change F * _ = _
  rw [den, num]
  ext k
  simp only [map_add, map_sub, map_nsmul, c1, coeff_mul_X_pow', c, coeff_X,
    coeff_X_pow]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases hk : k < 6
  · have v0 := hv 0
    have v1 := hv 1
    have v2 := hv 2
    have v3 := hv 3
    have v4 := hv 4
    have v5 := hv 5
    norm_num at v0 v1 v2 v3 v4 v5
    interval_cases k <;> norm_num [v0] <;> linarith
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+6 := ⟨k-6, by omega⟩
    simpa [show 1≤n+6 by omega, show 2≤n+6 by omega, show 3≤n+6 by omega,
      show 4≤n+6 by omega, show 5≤n+6 by omega, show 6≤n+6 by omega,
      show 1≠n+6 by omega, show 2≠n+6 by omega, show 3≠n+6 by omega, show 4≠n+6 by omega,
      show n+6≠1 by omega, show n+6≠2 by omega, show n+6≠3 by omega, show n+6≠4 by omega]
      using recM n

/-- Outside the all-hexagon case a strip has a distinguished first pentagon. -/
lemma strip_partition {X Y : Type} (a : ℕ) (E : X → ℕ → Prop)
    (h : Nonempty ({x // ∀ p, p ≤ a → ¬ E x p} ≃ Y)) :
    Nonempty (X ≃ (Y ⊕ {x // ∃ p, p ≤ a ∧ E x p})) := by
  classical
  obtain ⟨e⟩ := h
  refine ⟨(Equiv.sumCompl _).symm.trans (Equiv.sumCongr e (Equiv.subtypeEquivRight ?_))⟩
  intro x
  simp

/- Index the nonempty strips by the positions in a half-open interval.
A pair on this side always uses the excluded endpoint b+c. When the pair
collapses to a single position, a second subdivision there excludes it. -/
set_option maxHeartbeats 1500000 in
lemma quad_row (K : List ℕ → Type) (hit : ∀ s, K s → ℕ → Prop)
    (pent : ∀ a b c d e, 0 < a+b+c+d+e → Subsingleton (K [a,b,c,d,e]) ∧
      (Nonempty (K [a,b,c,d,e]) ↔ a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c))
    (flat : ∀ a b c d e f, 0 < a+b+c+d+e+f →
      (Nonempty (K [a,b,c,d,e,f]) ↔ a+f = c+d ∧ b+c = e+f))
    (empty : ∀ s, s.length = 6 → ∀ x p, ¬hit s x p)
    (a b c d : ℕ) (hd : 0 < d) (hb : d ≤ b) (ha : c ≤ a)
    (off : Nonempty ({x : K [a,b,c,d] // ∀ p, p ≤ a → ¬hit _ x p} ≃
      K [a+1,b-1,c,d-1])) :
  let cut (s : List ℕ) (p : ℕ) :=
    (s.foldr (fun a (t : List ℕ × (ℕ → List ℕ)) =>
      (a :: t.1, fun i => if i < a then i :: (a-i) :: t.1 else a :: t.2 (i-a)))
      ([], fun _ => [])).2 p
  (∀ s p, 3 ≤ s.length → s.length ≤ 5 → p < s.sum →
    ∃ e : {x : K s // hit s x p} ≃ {y : K (cut s p) // ¬hit (cut s p) y p},
      ∀ x q, q < s.sum → q ≠ p → (hit (cut s p) (e x).1 q ↔ hit s x.1 q)) →
  Nonempty (K [a,b,c,d] ≃
    (K [a+1,b-1,c,d-1] ⊕ ↥(Finset.Ico (max (a-c-d) (b-d)) (min (a+1) (b+c))))) := by
  classical
  intro cut prom
  let Q := [a,b,c,d]
  let Y p := [p,a-p,b,c,d]
  let I := Finset.Ico (max (a-c-d) (b-d)) (min (a+1) (b+c))
  have cut1 (p : ℕ) (hp : p ≤ a) : cut Q p = Y p := by
    simp only [Q,Y,cut,List.foldr_cons,List.foldr_nil]
    split_ifs <;> first | omega | (simp only [List.cons.injEq, and_true] <;>
      (repeat' apply And.intro) <;> omega)
  have cut2 (p q : ℕ) (hp : p ≤ q) (hq : q ≤ a) :
      cut (Y p) q = [p,q-p,a-q,b,c,d] := by
    simp only [Y,cut,List.foldr_cons,List.foldr_nil]
    split_ifs <;> first | omega | (simp only [List.cons.injEq, true_and, and_true]; (repeat' apply And.intro) <;> omega)
  have qsum : Q.sum = a+b+c+d := by simp [Q]; omega
  have first (p : ℕ) (hp : p ≤ a) :
      ∃ e : {x : K Q // hit _ x p} ≃ {y : K (Y p) // ¬hit _ y p},
        ∀ x q, q < Q.sum → q ≠ p → (hit _ (e x).1 q ↔ hit _ x.1 q) := by
    have h := prom Q p (by simp [Q]) (by simp [Q]) (by omega)
    rwa [cut1 p hp] at h
  have second (p q : ℕ) (hp : p ≤ q) (hq : q ≤ a) :
      (∃ y : K (Y p), hit _ y q) ↔ a = p+c+d ∧ q = b+c := by
    obtain ⟨e,_⟩ := prom (Y p) q (by simp [Y]) (by simp [Y]) (by simp [Y]; omega)
    rw [← nonempty_subtype, e.nonempty_congr, cut2 p q hp hq]
    constructor
    · rintro ⟨⟨w,_⟩⟩
      have := (flat p (q-p) (a-q) b c d (by omega)).mp ⟨w⟩
      omega
    · intro h
      obtain ⟨w⟩ := (flat p (q-p) (a-q) b c d (by omega)).mpr (by omega)
      exact ⟨w, empty _ rfl w q⟩
  have unique (p : ℕ) (hp : p ≤ a) (x z : K Q) (hx : hit _ x p) (hz : hit _ z p) : x = z := by
    obtain ⟨e,_⟩ := first p hp
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((pent p (a-p) b c d (by omega)).1.elim (e ⟨x,hx⟩).1 (e ⟨z,hz⟩).1)))
  have exists_at (p : ℕ) (hp : p ∈ I) : ∃ x : K Q, hit _ x p := by
    rw [Finset.mem_Ico] at hp
    obtain ⟨e,_⟩ := first p (by omega)
    obtain ⟨y⟩ := (pent p (a-p) b c d (by omega)).2.mpr (by omega)
    have hy : ¬ hit _ y p := fun h => by have := (second p p le_rfl (by omega)).mp ⟨y,h⟩; omega
    exact ⟨(e.symm ⟨y,hy⟩).1, (e.symm ⟨y,hy⟩).2⟩
  have one (x : K Q) (p q : ℕ) (hp : p ∈ I) (hq : q ∈ I)
      (hx : hit _ x p) (hx' : hit _ x q) : ¬p < q := by
    intro hl
    rw [Finset.mem_Ico] at hp hq
    obtain ⟨e,he⟩ := first p (by omega)
    have := (second p q hl.le (by omega)).mp
      ⟨(e ⟨x,hx⟩).1, (he _ q (by omega) hl.ne').mpr hx'⟩
    omega
  have cover (x : K Q) (p : ℕ) (hp : p ≤ a) (hx : hit _ x p) : ∃ q ∈ I, hit _ x q := by
    obtain ⟨e,_⟩ := first p hp
    have hY := (pent p (a-p) b c d (by omega)).2.mp ⟨(e ⟨x,hx⟩).1⟩
    by_cases h : p < b+c
    · exact ⟨p, Finset.mem_Ico.mpr (by omega),hx⟩
    have heq : p = b+c := by omega
    have hne : a ≠ p+c+d := by
      intro hb
      obtain ⟨y,hy⟩ := (second p p le_rfl hp).mpr ⟨hb,heq⟩
      have he : y = (e ⟨x,hx⟩).1 := (pent p (a-p) b c d (by omega)).1.elim _ _
      exact (e ⟨x,hx⟩).2 (he ▸ hy)
    let q := a-c-d
    have hq : q < p := by dsimp only [q]; omega
    obtain ⟨f,hf⟩ := first q (by omega)
    obtain ⟨y,hy⟩ := (second q p hq.le hp).mpr (by dsimp only [q]; omega)
    have hny : ¬hit _ y q := fun h => by have := (second q q le_rfl (by omega)).mp ⟨y,h⟩; omega
    let z := f.symm ⟨y,hny⟩
    have hz : hit _ z.1 p := (hf z p (by omega) hq.ne').mp (by
      dsimp only [z]; rw [f.apply_symm_apply]; exact hy)
    refine ⟨q,Finset.mem_Ico.mpr (by dsimp only [q] at *; omega),?_⟩
    rw [unique p hp x z.1 hx hz]; exact z.2
  choose f hf using exists_at
  let g : ↥I → {x : K Q // ∃ p, p ≤ a ∧ hit _ x p} :=
    fun i => ⟨f i i.2,i,by have := Finset.mem_Ico.mp i.2; omega,hf i i.2⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      have hi : hit _ (g i).1 i := hf i i.2
      have hj : hit _ (g i).1 j := h.symm ▸ (show hit _ (g j).1 j from hf j j.2)
      exact Subtype.ext (le_antisymm (le_of_not_gt (one _ _ _ j.2 i.2 hj hi))
        (le_of_not_gt (one _ _ _ i.2 j.2 hi hj)))
    · rintro ⟨x,p,hp,hx⟩
      obtain ⟨q,hq,hy⟩ := cover x p hp hx
      exact ⟨⟨q,hq⟩,Subtype.ext (unique q (by have := Finset.mem_Ico.mp hq; omega)
        _ x (hf q hq) hy)⟩
  obtain ⟨e⟩ := strip_partition a (hit Q) off
  exact ⟨e.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.ofBijective g hg).symm)⟩

lemma row_count {X Y : Type} (a b c d : ℕ)
    (h : Nonempty (X ≃ (Y ⊕ ↥(Finset.Ico (max (a-c-d) (b-d)) (min (a+1) (b+c))))))
    (hy : Finite Y) (hb : d ≤ b) :
    Finite X ∧ Nat.card X = Nat.card Y +
      (if a < b+c then a+d+1-b else b+2*c+d-a) := by
  obtain ⟨e⟩ := h
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_eq_fintype_card (α := ↥(Finset.Ico _ _)),
    Fintype.card_coe, Nat.card_Ico]
  simp only [min_def, max_def]
  split_ifs <;> omega

/- A strip can be glued on even if one or more of the other sides are zero.
Two gluings followed by a forced removal transfer a unit from b to a.
This proves the vanishing boundary condition without a separate cap rule. -/
lemma quad_base (K : List ℕ → Type)
    (empty : ∀ a, 0 < a → IsEmpty (K [a,0,0,0]))
    (flip : ∀ a b c d, Nonempty (K [a,b,c,d] ≃ K [b,a,d,c]))
    (glue : ∀ a b c d, Nonempty (K [a+1,b,c,d]) → Nonempty (K [a,b+1,c,d+1]))
    (rot : ∀ a b c d, Nonempty (K [a,b,c,d] ≃ K [b,c,d,a]))
    (row : ∀ a b c d, 0 < d → d ≤ b → c ≤ a →
      Nonempty (K [a,b,c,d] ≃ (K [a+1,b-1,c,d-1] ⊕
        ↥(Finset.Ico (max (a-c-d) (b-d)) (min (a+1) (b+c))))))
    (a b c : ℕ) (ha : b+2*c ≤ a) (hp : 0 < a) :
    IsEmpty (K [a,b,c,0]) := by
  induction c generalizing a b with
  | zero =>
    induction b generalizing a with
    | zero => exact empty a hp
    | succ b ih =>
      refine ⟨fun x => ?_⟩
      have h1 := glue b 0 0 a ((Classical.choice (rot a (b+1) 0 0)).nonempty_congr.mp ⟨x⟩)
      have h2 := glue 0 0 (a+1) b ((Classical.choice (rot b 1 0 (a+1))).nonempty_congr.mp h1)
      have h3 := (Classical.choice (rot 0 1 (a+1) (b+1))).nonempty_congr.mp h2
      obtain ⟨z⟩ := (Classical.choice (rot 1 (a+1) (b+1) 0)).nonempty_congr.mp h3
      obtain ⟨e⟩ := row (a+1) (b+1) 0 1 (by omega) (by omega) (by omega)
      rcases e z with y | ⟨i,hi⟩
      · exact (ih (a+1+1) (by omega) (by omega)).false y
      · rw [Finset.mem_Ico] at hi; omega
  | succ c ih =>
    refine ⟨fun x => ?_⟩
    obtain ⟨e⟩ := flip a b (c+1) 0
    obtain ⟨f⟩ := row b a 0 (c+1) (by omega) (by omega) (by omega)
    rcases f (e x) with y | ⟨i,hi⟩
    · obtain ⟨g⟩ := flip (b+1) (a-1) 0 c
      exact (ih (a-1) (b+1) (by omega) (by omega)).false (g y)
    · rw [Finset.mem_Ico] at hi; omega

lemma periodic_step (r : ℕ) :
    (r-3)*(r-3+3) + (if (r-3)%3 = 0 then 0 else 2) + 6*r =
      r*(r+3) + (if r%3 = 0 then 0 else 2) := by
  by_cases h : r < 3
  · interval_cases r <;> norm_num
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [hk, add_comm 3 k, Nat.add_sub_cancel, Nat.add_mod_right]
  ring

lemma triangle_step (t : ℕ) (ht : 0 < t) :
    3*(t-2)*(t-2+1) + 6*(2*t-1) = 3*t*(t+1) := by
  match t with
  | 0 => omega
  | 1 => norm_num
  | k+2 =>
    rw [Nat.add_sub_cancel, show 2*(k+2)-1 = 2*k+3 by omega]
    ring

/- In a sector determined by the four inequalities below, r drops by three
and t by two at every strip. The first step identity includes the two short
last steps, which account for the dependence on r modulo three. -/
set_option maxHeartbeats 600000 in
lemma quad_formula (K : List ℕ → Type)
    (base : ∀ a b c, b+2*c ≤ a → 0 < a → IsEmpty (K [a,b,c,0]))
    (row : ∀ a b c d, 0 < d → d ≤ b → c ≤ a →
      Nonempty (K [a,b,c,d] ≃ (K [a+1,b-1,c,d-1] ⊕
        ↥(Finset.Ico (max (a-c-d) (b-d)) (min (a+1) (b+c))))))
    (a b c d : ℕ) (hp : 0 < a) (ha : c ≤ a) (hb : d ≤ b)
    (hu : b ≤ a+d+1) (hv : b+2*c ≤ a+2*d) :
    let r := b+2*c+d-a
    let t := b+c-a
    Finite (K [a,b,c,d]) ∧
      6*Nat.card (K [a,b,c,d]) + 3*t*(t+1) = r*(r+3) + (if r%3 = 0 then 0 else 2) := by
  induction d generalizing a b with
  | zero =>
    have h0 := base a b c (by omega) hp
    refine ⟨inferInstance, ?_⟩
    simp only [Nat.card_of_isEmpty, show b+2*c+0-a = 0 by omega,
      show b+c-a = 0 by omega]
    norm_num
  | succ d ih =>
    let r := b+2*c+(d+1)-a
    let t := b+c-a
    obtain ⟨hf,hv'⟩ := ih (a+1) (b-1) (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨hf',eq⟩ := row_count _ _ _ _ (row a b c (d+1) (by omega) hb ha) hf hb
    refine ⟨hf',?_⟩
    change 6*Nat.card (K [a,b,c,d+1]) + 3*t*(t+1) = r*(r+3) + (if r%3 = 0 then 0 else 2)
    rw [show b-1+2*c+d-(a+1) = r-3 by dsimp only [r]; omega,
      show b-1+c-(a+1) = t-2 by dsimp only [t]; omega] at hv'
    rw [eq, Nat.succ_sub_one, Nat.mul_add, ← periodic_step, ← hv']
    by_cases h : a < b+c
    · rw [if_pos h]
      have ht : 0 < t := by dsimp only [t]; omega
      have hr : r = a+(d+1)+1-b+(2*t-1) := by dsimp only [r,t]; omega
      rw [hr,Nat.mul_add 6 (a+(d+1)+1-b), ← triangle_step t ht]
      omega
    · have ht : t = 0 := by dsimp only [t]; omega
      rw [if_neg h,ht]
      dsimp only [r]
      omega

/- Rotate to the opposite equal side for a cut on the short side.
For either long side, read the offset from its endpoint on the short one.
Exchange the first two and the last two entries to stay in the sector
of the strip formula. In this exchange r is negated modulo three. -/
set_option maxHeartbeats 900000 in
lemma split_value (K : List ℕ → Type)
    (rot : ∀ a b c d, Nonempty (K [a,b,c,d] ≃ K [b,c,d,a]))
    (flip : ∀ a b c d, Nonempty (K [a,b,c,d] ≃ K [b,a,d,c]))
    (base : ∀ a b c, b+2*c ≤ a → 0 < a → IsEmpty (K [a,b,c,0]))
    (row : ∀ a b c d, 0 < d → d ≤ b → c ≤ a →
      Nonempty (K [a,b,c,d] ≃ (K [a+1,b-1,c,d-1] ⊕
        ↥(Finset.Ico (max (a-c-d) (b-d)) (min (a+1) (b+c))))))
    (n : ℕ) (hn : 0 < n) :
  let cut (s : List ℕ) (p : ℕ) :=
    (s.foldr (fun a (t : List ℕ × (ℕ → List ℕ)) =>
      (a :: t.1, fun i => if i < a then i :: (a-i) :: t.1 else a :: t.2 (i-a)))
      ([], fun _ => [])).2 p
  ∀ p, p < 3*n+2 →
    let i := if p ≤ n then p else if p ≤ 2*n+1 then p-n else 3*n+2-p
    let a := if p ≤ n then n else n+3
    6 * Nat.card (K (cut [n,n+1,n+1] p)) =
      n*(n+3) + 2*i*(a-i) + (if (n+i)%3 = 0 then 0 else 2) := by
  intro cut
  have R a b c d := Nat.card_congr (Classical.choice (rot a b c d))
  have F a b c d := Nat.card_congr (Classical.choice (flip a b c d))
  have short (i : ℕ) (hi : i ≤ n) :
      6*Nat.card (K [n+1,n+1,i,n-i]) =
        n*(n+3) + 2*i*(n-i) + (if (n+i)%3 = 0 then 0 else 2) := by
    by_cases h : 2*i ≤ n
    · have hq := (quad_formula K base row (n+1) (n+1) i (n-i)
        (by omega) (by omega) (by omega) (by omega) (by omega)).2
      rw [show n+1+2*i+(n-i)-(n+1) = n+i by omega,
        show n+1+i-(n+1) = i by omega] at hq
      have poly : (n+i)*(n+i+3) = n*(n+3)+2*i*(n-i)+3*i*(i+1) := by
        zify [hi]; ring
      omega
    · rw [F]
      have hq := (quad_formula K base row (n+1) (n+1) (n-i) i
        (by omega) (by omega) (by omega) (by omega) (by omega)).2
      rw [show n+1+2*(n-i)+i-(n+1) = 2*n-i by omega,
        show n+1+(n-i)-(n+1) = n-i by omega] at hq
      have poly : (2*n-i)*(2*n-i+3) = n*(n+3)+2*i*(n-i)+3*(n-i)*(n-i+1) := by
        zify [hi,show i ≤ 2*n by omega]; ring
      have hv : (2*n-i)%3 = 0 ↔ (n+i)%3 = 0 := by omega
      rw [if_congr hv rfl rfl] at hq
      omega
  have long (i : ℕ) (hi : 0 < i) (hi' : i ≤ n+1) :
      6*Nat.card (K [n+1,n,i,n+1-i]) =
        n*(n+3) + 2*i*(n+3-i) + (if (n+i)%3 = 0 then 0 else 2) := by
    by_cases h : 2*i ≤ n+1
    · have hq := (quad_formula K base row (n+1) n i (n+1-i)
        (by omega) (by omega) (by omega) (by omega) (by omega)).2
      rw [show n+2*i+(n+1-i)-(n+1) = n+i by omega,
        show n+i-(n+1) = i-1 by omega] at hq
      have poly : (n+i)*(n+i+3) = n*(n+3)+2*i*(n+3-i)+3*(i-1)*(i-1+1) := by
        zify [show i ≤ n+3 by omega,show 1 ≤ i by omega]; ring
      omega
    · rw [F]
      have hq := (quad_formula K base row n (n+1) (n+1-i) i
        (by omega) (by omega) (by omega) (by omega) (by omega)).2
      rw [show n+1+2*(n+1-i)+i-n = 2*n+3-i by omega,
        show n+1+(n+1-i)-n = n+2-i by omega] at hq
      have poly : (2*n+3-i)*(2*n+3-i+3) =
          n*(n+3)+2*i*(n+3-i)+3*(n+2-i)*(n+2-i+1) := by
        zify [show i ≤ n+3 by omega,show i ≤ n+2 by omega,show i ≤ 2*n+3 by omega]; ring
      have hv : (2*n+3-i)%3 = 0 ↔ (n+i)%3 = 0 := by omega
      rw [if_congr hv rfl rfl] at hq
      omega
  intro p hp i a
  by_cases hs : p ≤ n
  · have hc : cut [n,n+1,n+1] p = [p,n-p,n+1,n+1] := by
      simp only [cut,List.foldr_cons,List.foldr_nil]
      split_ifs <;> first | omega | (simp only [List.cons.injEq, and_true] <;>
        (repeat' apply And.intro) <;> omega)
    simp only [i,a,if_pos hs]
    rw [hc,R,R]
    exact short p hs
  by_cases hm : p < 2*n+1
  · have hc : cut [n,n+1,n+1] p = [n,p-n,n+1-(p-n),n+1] := by
      simp only [cut,List.foldr_cons,List.foldr_nil]
      split_ifs <;> first | omega | rfl
    simp only [i,a,if_neg hs,if_pos hm.le]
    rw [hc,R,R,R]
    exact long (p-n) (by omega) (by omega)
  · have hc : cut [n,n+1,n+1] p = [n,n+1,n+1-(3*n+2-p),3*n+2-p] := by
      simp only [cut,List.foldr_cons,List.foldr_nil]
      split_ifs <;> first | omega | (simp only [List.cons.injEq, true_and, and_true]; (repeat' apply And.intro) <;> omega)
    have hi : i = 3*n+2-p := by dsimp only [i]; split_ifs <;> omega
    have ha : a = n+3 := if_neg hs
    rw [hc,F,hi,ha]
    exact long _ (by omega) (by omega)

/- A positive total is preserved by stripping as long as the two neighbours
are positive. Consequently the single polygon of perimeter five or six is
never needed. -/
lemma transfer_class {A B : Type} {P Q : Prop} (h : Nonempty (A ≃ B)) (hp : P ↔ Q) :
    (Subsingleton A ∧ (Nonempty A ↔ P)) ↔ (Subsingleton B ∧ (Nonempty B ↔ Q)) := by
  obtain ⟨e⟩ := h
  rw [e.subsingleton_congr, e.nonempty_congr, hp]

lemma disjoint_class {A B : Type} {P Q R : Prop}
    (ha : Subsingleton A ∧ (Nonempty A ↔ P))
    (hb : Subsingleton B ∧ (Nonempty B ↔ Q))
    (hd : P → Q → False) (hr : R ↔ P ∨ Q) :
    Subsingleton (A ⊕ B) ∧ (Nonempty (A ⊕ B) ↔ R) := by
  refine ⟨⟨?_⟩,?_⟩
  · rintro (x|x) (y|y)
    · exact congrArg Sum.inl (ha.1.elim _ _)
    · exact (hd (ha.2.mp ⟨x⟩) (hb.2.mp ⟨y⟩)).elim
    · exact (hd (ha.2.mp ⟨y⟩) (hb.2.mp ⟨x⟩)).elim
    · exact congrArg Sum.inr (hb.1.elim _ _)
  · rw [hr,← ha.2,← hb.2]
    constructor
    · rintro ⟨x|y⟩
      · exact Or.inl ⟨x⟩
      · exact Or.inr ⟨y⟩
    · rintro (h|h)
      · exact h.map Sum.inl
      · exact h.map Sum.inr

/- On a five-sided boundary the only possible hit is at p = b+c-e.
A pentagon there forces equality in the first of the five inequalities.
All other fillings reduce to a strictly smaller five-sided boundary. -/
set_option maxHeartbeats 700000 in
lemma pent_row (K : List ℕ → Type) (hit : ∀ s, K s → ℕ → Prop)
    (flat : ∀ a b c d e f, 0 < a+b+c+d+e+f → Subsingleton (K [a,b,c,d,e,f]) ∧
      (Nonempty (K [a,b,c,d,e,f]) ↔ a+f = c+d ∧ b+c = e+f))
    (empty : ∀ s, s.length = 6 → ∀ x p, ¬hit s x p)
    (a b c d e : ℕ) (hb : 0 < b) (he : 0 < e)
    (off : Nonempty ({x : K [a,b,c,d,e] // ∀ p, p ≤ a → ¬hit _ x p} ≃
      K [a+1,b-1,c,d,e-1])) :
  let cut (s : List ℕ) (p : ℕ) :=
    (s.foldr (fun a (t : List ℕ × (ℕ → List ℕ)) =>
      (a :: t.1, fun i => if i < a then i :: (a-i) :: t.1 else a :: t.2 (i-a)))
      ([], fun _ => [])).2 p
  (∀ s p, 3 ≤ s.length → s.length ≤ 5 → p < s.sum →
    ∃ f : {x : K s // hit s x p} ≃ {y : K (cut s p) // ¬hit (cut s p) y p},
      ∀ x q, q < s.sum → q ≠ p → (hit (cut s p) (f x).1 q ↔ hit s x.1 q)) →
  (Subsingleton (K [a+1,b-1,c,d,e-1]) ∧
    (Nonempty (K [a+1,b-1,c,d,e-1]) ↔
      a+1 ≤ c+d ∧ b-1 ≤ d+(e-1) ∧ c ≤ e-1+(a+1) ∧ d ≤ a+1+(b-1) ∧ e-1 ≤ b-1+c)) →
  Subsingleton (K [a,b,c,d,e]) ∧
    (Nonempty (K [a,b,c,d,e]) ↔ a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c) := by
  intro cut prom ih
  let S := [a,b,c,d,e]
  have single (p : ℕ) (hp : p ≤ a) :
      Subsingleton {x : K S // hit _ x p} ∧
        (Nonempty {x : K S // hit _ x p} ↔ a = c+d ∧ p+e = b+c) := by
    have hc : cut S p = [p,a-p,b,c,d,e] := by
      simp only [S,cut,List.foldr_cons,List.foldr_nil]
      split_ifs <;> first | omega | (simp only [List.cons.injEq, and_true] <;>
        (repeat' apply And.intro) <;> omega)
    have h := prom S p (by simp [S]) (by simp [S]) (by simp [S]; omega)
    rw [hc] at h
    obtain ⟨f,_⟩ := h
    obtain ⟨hu,hv⟩ := flat p (a-p) b c d e (by omega)
    rw [f.subsingleton_congr,f.nonempty_congr]
    refine ⟨inferInstance,?_⟩
    constructor
    · rintro ⟨⟨z,_⟩⟩
      have := hv.mp ⟨z⟩
      omega
    · intro hh
      obtain ⟨z⟩ := hv.mpr (by omega)
      exact ⟨z,empty _ rfl z p⟩
  have onRow : Subsingleton {x : K S // ∃ p, p ≤ a ∧ hit _ x p} ∧
      (Nonempty {x : K S // ∃ p, p ≤ a ∧ hit _ x p} ↔ a = c+d ∧ e ≤ b+c ∧ b+c ≤ a+e) := by
    refine ⟨⟨?_⟩,?_⟩
    · rintro ⟨x,p,hp,hx⟩ ⟨y,q,hq,hy⟩
      have hx' := (single p hp).2.mp ⟨x,hx⟩
      have hy' := (single q hq).2.mp ⟨y,hy⟩
      have eq : q = p := by omega
      subst q
      exact Subtype.ext (congrArg (fun z : {x : K S // hit _ x p} => z.val) ((single p hp).1.elim ⟨x,hx⟩ ⟨y,hy⟩))
    · constructor
      · rintro ⟨⟨x,p,hp,hx⟩⟩
        have := (single p hp).2.mp ⟨x,hx⟩
        omega
      · intro hh
        obtain ⟨x,hx⟩ := (single (b+c-e) (by omega)).2.mpr (by omega)
        exact ⟨x,b+c-e,by omega,hx⟩
  obtain ⟨u⟩ := strip_partition a (hit S) off
  rw [u.subsingleton_congr, u.nonempty_congr]
  exact disjoint_class ih onRow (by omega) (by omega)

/- Flat patches. A strip preserves the two linear closing equations.
When no side has two positive neighbours, the positive sides are adjacent
or opposite. For opposite arms the four strip moves below shorten both
arms. They stop at two hexagons sharing an edge. -/
set_option maxHeartbeats 1400000 in
lemma flat_class (K : List ℕ → Type)
    (move : ∀ a b c d e f, Nonempty (K [a,b,c,d,e,f] ≃ K [b,c,d,e,f,a]))
    (strip : ∀ a b c d e f, 0 < b → 0 < f →
      Nonempty (K [a,b,c,d,e,f] ≃ K [a+1,b-1,c,d,e,f-1]))
    (exclude : ∀ a b, 0 < a+b → IsEmpty (K [a,b,0,0,0,0]))
    (start : Nat.card (K [1,0,0,1,0,0]) = 1) :
    ∀ a b c d e f, 0 < a+b+c+d+e+f → Subsingleton (K [a,b,c,d,e,f]) ∧
      (Nonempty (K [a,b,c,d,e,f]) ↔ a+f = c+d ∧ b+c = e+f) := by
  let P a b c d e f := Subsingleton (K [a,b,c,d,e,f]) ∧
    (Nonempty (K [a,b,c,d,e,f]) ↔ a+f = c+d ∧ b+c = e+f)
  have rot (a b c d e f) : P a b c d e f ↔ P b c d e f a :=
    transfer_class (move a b c d e f) (by omega)
  have step (a b c d e f) (hb : 0 < b) (hf : 0 < f) :
      P a b c d e f ↔ P (a+1) (b-1) c d e (f-1) :=
    transfer_class (strip a b c d e f hb hf) (by omega)
  have atB (a b c d e f) :
      P (a+1) b (c+1) d e f ↔ P a (b+1) c d e f :=
    (rot _ _ _ _ _ _).trans ((step b (c+1) d e f (a+1) (by omega) (by omega)).trans
      (rot _ _ _ _ _ _).symm)
  have atC (a b c d e f) :
      P a (b+1) c (d+1) e f ↔ P a b (c+1) d e f :=
    (rot _ _ _ _ _ _).trans ((atB b c d e f a).trans (rot _ _ _ _ _ _).symm)
  have shorten (u v : ℕ) :
      P (u+2) 0 0 (v+1) 0 0 ↔ P (u+1) 0 0 v 0 0 :=
    (step (u+1) 1 0 (v+1) 0 1 (by omega) (by omega)).symm.trans
      ((atC (u+1) 0 0 v 0 1).trans ((atB u 0 0 v 0 1).trans
        (step u 1 0 v 0 1 (by omega) (by omega))))
  have endCase (a b) (h : 0 < a+b) : P a b 0 0 0 0 := by
    have he := exclude a b h
    exact ⟨inferInstance,iff_of_false (fun ⟨x⟩ => he.false x) (by omega)⟩
  have line (a d : ℕ) (h : 0 < a+d) : P a 0 0 d 0 0 := by
    induction a generalizing d with
    | zero =>
      rw [rot,rot,rot]
      exact endCase _ _ (by omega)
    | succ a ih =>
      cases d with
      | zero => exact endCase _ _ (by omega)
      | succ d =>
        cases a with
        | zero =>
          cases d with
          | zero =>
            obtain ⟨hu,hv⟩ := Nat.card_eq_one_iff_unique.mp start
            exact ⟨hu,iff_of_true hv (by omega)⟩
          | succ d =>
            rw [rot,rot,rot,shorten]
            exact endCase _ _ (by omega)
        | succ a =>
          rw [shorten]
          exact ih d (by omega)
  suffices ∀ N a b c d e f : ℕ, a+b+c+d+e+f ≤ N → 0 < a+b+c+d+e+f → P a b c d e f from
    fun a b c d e f h => this _ _ _ _ _ _ _ le_rfl h
  intro N
  induction N with
  | zero => intros; omega
  | succ N ih =>
    have peel (a b c d e f : ℕ) (h : a+b+c+d+e+f ≤ N+1) (hb : 0 < b) (hf : 0 < f) :
        P a b c d e f :=
      (step _ _ _ _ _ _ hb hf).mpr (ih _ _ _ _ _ _ (by omega) (by omega))
    have front (a b c d e f : ℕ) (h : a+b+c+d+e+f ≤ N+1) (ha : 0 < a) :
        P a b c d e f := by
      by_cases hc : 0 < c
      · rw [rot]; exact peel _ _ _ _ _ _ (by omega) hc ha
      by_cases he : 0 < e
      · rw [rot,rot,rot,rot,rot]; exact peel _ _ _ _ _ _ (by omega) ha he
      rw [show c = 0 by omega,show e = 0 by omega]
      by_cases hb : 0 < b
      · by_cases hf : 0 < f
        · exact peel _ _ _ _ _ _ (by omega) hb hf
        by_cases hd : 0 < d
        · rw [rot,rot]; exact peel _ _ _ _ _ _ (by omega) hd hb
        rw [show f = 0 by omega,show d = 0 by omega]
        exact endCase _ _ (by omega)
      rw [show b = 0 by omega]
      by_cases hf : 0 < f
      · by_cases hd : 0 < d
        · rw [rot,rot,rot,rot]; exact peel _ _ _ _ _ _ (by omega) hf hd
        rw [show d = 0 by omega,rot,rot,rot,rot,rot]
        exact endCase _ _ (by omega)
      rw [show f = 0 by omega]
      exact line a d (by omega)
    intro a b c d e f h hpos
    by_cases ha : 0 < a
    · exact front _ _ _ _ _ _ h ha
    rw [rot]
    by_cases hb : 0 < b
    · exact front _ _ _ _ _ _ (by omega) hb
    rw [rot]
    by_cases hc : 0 < c
    · exact front _ _ _ _ _ _ (by omega) hc
    rw [rot]
    by_cases hd : 0 < d
    · exact front _ _ _ _ _ _ (by omega) hd
    rw [rot]
    by_cases he : 0 < e
    · exact front _ _ _ _ _ _ (by omega) he
    rw [rot]
    exact front _ _ _ _ _ _ (by omega) (by omega)

set_option maxHeartbeats 700000 in
lemma pent_class (K : List ℕ → Type)
    (move : ∀ a b c d e, Nonempty (K [a,b,c,d,e] ≃ K [b,c,d,e,a]))
    (exclude : ∀ a b, 0 < a+b → IsEmpty (K [a,b,0,0,0]))
    (row : ∀ a b c d e, 0 < b → 0 < e →
      (Subsingleton (K [a+1,b-1,c,d,e-1]) ∧
        (Nonempty (K [a+1,b-1,c,d,e-1]) ↔
          a+1 ≤ c+d ∧ b-1 ≤ d+(e-1) ∧ c ≤ e-1+(a+1) ∧ d ≤ a+1+(b-1) ∧ e-1 ≤ b-1+c)) →
      Subsingleton (K [a,b,c,d,e]) ∧
        (Nonempty (K [a,b,c,d,e]) ↔ a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c)) :
    ∀ a b c d e, 0 < a+b+c+d+e → Subsingleton (K [a,b,c,d,e]) ∧
      (Nonempty (K [a,b,c,d,e]) ↔ a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c) := by
  let P a b c d e := Subsingleton (K [a,b,c,d,e]) ∧
    (Nonempty (K [a,b,c,d,e]) ↔ a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c)
  have rot (a b c d e) : P a b c d e ↔ P b c d e a :=
    transfer_class (move a b c d e) (by omega)
  have endCase (a b) (h : 0 < a+b) : P a b 0 0 0 := by
    have he := exclude a b h
    exact ⟨inferInstance,iff_of_false (fun ⟨x⟩ => he.false x) (by omega)⟩
  suffices ∀ N a b c d e : ℕ, a+b+c+d+e ≤ N → 0 < a+b+c+d+e → P a b c d e from
    fun a b c d e h => this _ _ _ _ _ _ le_rfl h
  intro N
  induction N with
  | zero => intros; omega
  | succ N ih =>
    have peel (a b c d e : ℕ) (h : a+b+c+d+e ≤ N+1) (hb : 0 < b) (he : 0 < e) :
        P a b c d e :=
      row a b c d e hb he (ih _ _ _ _ _ (by omega) (by omega))
    have front (a b c d e : ℕ) (h : a+b+c+d+e ≤ N+1) (ha : 0 < a) : P a b c d e := by
      by_cases hc : 0 < c
      · rw [rot]; exact peel _ _ _ _ _ (by omega) hc ha
      by_cases hd : 0 < d
      · rw [rot,rot,rot,rot]; exact peel _ _ _ _ _ (by omega) ha hd
      rw [show c = 0 by omega, show d = 0 by omega]
      by_cases he : 0 < e
      · by_cases hb : 0 < b
        · exact peel _ _ _ _ _ (by omega) hb he
        rw [show b = 0 by omega,rot,rot,rot,rot]
        exact endCase _ _ (by omega)
      rw [show e = 0 by omega]
      exact endCase _ _ (by omega)
    intro a b c d e h hp
    by_cases ha : 0 < a
    · exact front _ _ _ _ _ h ha
    rw [rot]
    by_cases hb : 0 < b
    · exact front _ _ _ _ _ (by omega) hb
    rw [rot]
    by_cases hc : 0 < c
    · exact front _ _ _ _ _ (by omega) hc
    rw [rot]
    by_cases hd : 0 < d
    · exact front _ _ _ _ _ (by omega) hd
    rw [rot]
    exact front _ _ _ _ _ (by omega) (by omega)

lemma length_sides (s w : List ℕ) :
    (s.foldl (fun u a => u ++ side a) w).length = w.length + 2*s.sum + s.length := by
  induction s generalizing w with
  | nil => simp
  | cons a s ih => rw [List.foldl_cons, ih, List.length_append, side_len, List.sum_cons,
      List.length_cons]; omega

lemma no_pentagons {M : MapData} (h : ((inside M).filter (fun F => F.card = 5)).card = 0)
    (ho : 6 ≤ (outside M).card) (d : Fin M.size) : (orbit (face M) d).card ≠ 5 := by
  intro he
  have hi : orbit (face M) d ∈ inside M :=
    Finset.mem_erase.mpr ⟨fun h => by rw [h] at he; omega, orbit_mem _ _⟩
  have hh : 0 < ((inside M).filter (fun F => F.card = 5)).card :=
    Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨hi,he⟩⟩
  omega

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a198014_R1.H1 := by
  intro promote strip
  obtain ⟨promotion,detach⟩ := restricted_operations promote strip
  classical
  let symm (n : ℕ) (c : Classes (boundary n)) : Subgroup (Equiv.Perm (Fin 2)) := by
    classical
    let M := c.out.val
    let d := if h : ∃ z ∈ outside M, boundaryWord M z = boundary n ∨
        boundaryWord M z = (boundary n).reverse then Classical.choose h else M.root
    let corners (i : Fin 2) : Set (Fin M.size) :=
      let j := (2*n+1)*i.val
      let k := if boundaryWord M d = boundary n then j else (boundary n).length-2-j
      let z := (face M ^ k) d
      {z,M.flip z}
    let D : Subgroup (Equiv.Perm (Fin M.size)) :=
      Subgroup.centralizer {M.flip} ⊓
      (MulAction.stabilizer (ConjAct (Equiv.Perm (Fin M.size))) ({M.turn,M.turn⁻¹} : Set _)).comap
        (ConjAct.toConjAct : Equiv.Perm (Fin M.size) ≃* _).toMonoidHom ⊓
      MulAction.stabilizer (Equiv.Perm (Fin M.size)) {z | z ∈ outside M ∨ M.flip z ∈ outside M}
    exact Subgroup.closure {s | ∃ h ∈ D, ∀ i, h • corners i = corners (s i)}
  let fixed (n : ℕ) (g : Equiv.Perm (Fin 2)) :=
    Nat.card (Σ c : Classes (boundary n), MulAction.fixedBy ((Equiv.Perm (Fin 2)) ⧸ symm n c) g)
  let K (s : List ℕ) :=
    let w := s.foldl (fun w a => w ++ side a) []
    Quot (fun P Q : {M : MapData //
      (if s.length = 3 then IsPatch w M else
       (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
       (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
       (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
       (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
       3 ≤ (orbits M.turn).card ∧
       (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
         Relation.ReflTransGen (avoiding M v) d e) ∧
       (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
       (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
       (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
       (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
       ((inside M).filter (fun F => F.card = 5)).card + s.length = 6)
      ∧ boundaryWord M M.root = w} =>
      ∃ h : Fin P.val.size ≃ Fin Q.val.size,
        (∀ d, h (P.val.flip d) = Q.val.flip (h d)) ∧
        (∀ d, h (P.val.turn d) = Q.val.turn (h d)) ∧ h P.val.root = Q.val.root)
  let hit (s : List ℕ) (x : K s) (p : ℕ) :=
    let w := s.foldl (fun w a => w ++ side a) []
    let pos := 0 :: (List.range w.length).filter fun i => w[i]?.getD 0 == 3
    let M := x.out.val
    (orbit (face M) (M.flip ((face M ^ (pos[p]?.getD 0)) M.root))).card = 5
  have empty : ∀ s, s.length = 6 → ∀ x p, ¬hit s x p := by
    intro s hs x p
    let M := x.out.val
    have h := x.out.property.1
    rw [if_neg (by omega : ¬ s.length = 3)] at h
    have h5 : ((inside M).filter (fun F => F.card = 5)).card + s.length = 6 :=
      h.2.2.2.2.2.2.2.2.2.2
    have hL := congrArg List.length x.out.property.2
    change (boundaryWord M M.root).length = (s.foldl (fun u a => u ++ side a) []).length at hL
    rw [boundaryWord, List.length_map, List.length_range, length_sides] at hL
    exact no_pentagons (M := M) (by omega) (by omega) _
  obtain ⟨move,flip,ex4,ex5,ex6⟩ := boundary_facts
  have rot4 (a b c d : ℕ) : Nonempty (K [a,b,c,d] ≃ K [b,c,d,a]) :=
    move a [b,c,d] (by simp) (by simp)
  have rot5 (a b c d e : ℕ) : Nonempty (K [a,b,c,d,e] ≃ K [b,c,d,e,a]) :=
    move a [b,c,d,e] (by simp) (by simp)
  have rot6 (a b c d e f : ℕ) : Nonempty (K [a,b,c,d,e,f] ≃ K [b,c,d,e,f,a]) :=
    move a [b,c,d,e,f] (by simp) (by simp)
  have off6 (a b c d e f : ℕ) (hb : 0 < b) (hf : 0 < f) :
      Nonempty (K [a,b,c,d,e,f] ≃ K [a+1,b-1,c,d,e,f-1]) := by
    obtain ⟨u⟩ := detach a b f [c,d,e] (by simp) (by simp) hb hf
    let eq : {x : K [a,b,c,d,e,f] // ∀ p, p ≤ a → ¬hit _ x p} ≃ K [a,b,c,d,e,f] :=
      Equiv.subtypeUnivEquiv (fun x p _ => empty _ rfl x p)
    exact ⟨eq.symm.trans u⟩
  have flat := flat_class K rot6 off6 ex6 start
  have hexagons a b c d e f h := (flat a b c d e f h).2
  have pentagons := pent_class K rot5 ex5 (fun a b c d e hb he =>
    pent_row K hit flat empty a b c d e hb he
      (detach a b e [c,d] (by simp) (by simp) hb he) promotion)
  have rows := fun (a b c d : ℕ) (hd : 0 < d) (hb : d ≤ b) (ha : c ≤ a) =>
    quad_row K hit pentagons hexagons empty a b c d hd hb ha
      (detach a b d [c] (by simp) (by simp) (by omega) hd) promotion
  have glue (a b c d : ℕ) (h : Nonempty (K [a+1,b,c,d])) :
      Nonempty (K [a,b+1,c,d+1]) := by
    obtain ⟨e⟩ := detach a (b+1) (d+1) [c] (by simp) (by simp) (by omega) (by omega)
    exact ⟨(e.symm (Classical.choice h)).1⟩
  have base := quad_base K ex4 flip glue rot4 rows
  let m (n : ℕ) := if n = 0 then 0 else Nat.card (K [n,n+1,n+1])
  have value : ∀ n : ℕ, 3*(m n:ℤ) = 2*(n:ℤ)*(n+1)^2 + if n%3=1 then 1 else 0 := by
    intro n
    by_cases he : n = 0
    · subst n; norm_num [m]
    have hn := Nat.pos_of_ne_zero he
    have cov : ∀ x, ∃ p, p < 3*n+2 ∧ hit [n,n+1,n+1] x p := by
      intro x
      have hM : IsPatch (boundary n) x.out.val := x.out.property.1
      have hw : boundaryWord x.out.val x.out.val.root = boundary n := x.out.property.2
      exact site_cover hM hw
    simp only [m, if_neg he]
    exact enumeration K hit pentagons hexagons empty n hn cov promotion
      (split_value K rot4 flip base rows n hn)
  refine ⟨m, fun n hn => ⟨?_,?_⟩, marked_series m value⟩
  · have h := value n
    have hp : 0 < 2*(n:ℤ)*(n+1)^2 := by positivity
    split_ifs at h <;> omega
  · change fixed n 1 = m n
    simp only [m, if_neg hn.ne']
    exact orientations n hn


end OMA.R_oeis_a198014_R1_H1_R1
