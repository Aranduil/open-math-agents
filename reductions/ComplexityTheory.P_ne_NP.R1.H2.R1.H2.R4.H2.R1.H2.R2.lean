import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1

-- Credit: @GXL566

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1_H2_R2

open ComplexityTheory

/- Replace each vertex by a triangle on the three colours, and each edge by
three edges joining matching colours. Adding one isolated vertex per triangle
makes the half-cover budget tight. The two unproved hypotheses concern
uniform polynomial-time simulation and the hardness of 3-colouring. -/

def H1 : Prop :=
  let expand (n : Nat) (x : List Bool) : List Bool :=
    List.ofFn fun k : Fin ((4*n)*(4*n)) =>
      let i := k.val / (4*n)
      let j := k.val % (4*n)
      decide (i < j ∧ j < 3*n ∧ (i/3 = j/3 ∨
        (i%3 = j%3 ∧ x[i/3*n + j/3]? = some true)))
  ∀ D : List Bool → Bool, IsPolyTime D →
    ∃ E : List Bool → Bool, IsPolyTime E ∧
      ∀ (n : Nat) (x : List Bool), 0 < n → x.length = n*n → E x = D (expand n x)

def H2 : Prop :=
  let proper (n : Nat) (x : List Bool) : Prop :=
    ∃ f : Nat → Nat, (∀ i, f i < 3) ∧ ∀ i j, i < j → j < n →
      x[i*n+j]? = some true → f i ≠ f j
  ¬ ∃ E : List Bool → Bool, IsPolyTime E ∧
    ∀ (n : Nat) (x : List Bool), 0 < n → x.length = n*n → (E x = true ↔ proper n x)

theorem bridge :
  let edge (n : Nat) (x : List Bool) (i j : Nat) : Prop :=
    j < 3*n ∧ (i/3 = j/3 ∨ (i%3 = j%3 ∧ x[i/3*n + j/3]? = some true))
  let proper (n : Nat) (x : List Bool) : Prop :=
    ∃ f : Nat → Nat, (∀ i, f i < 3) ∧ ∀ i j, i < j → j < n →
      x[i*n+j]? = some true → f i ≠ f j
  let _chosen (n : Nat) (f : Nat → Nat) :=
    (List.range (3*n)).filter (fun i => decide (i%3 ≠ f (i/3)))
  let _cover (n : Nat) (x : List Bool) : Prop :=
    ∃ c : List Nat, c.Nodup ∧ 2*c.length ≤ 4*n ∧ (∀ i ∈ c, i < 4*n) ∧
      ∀ i j, i < j → edge n x i j → i ∈ c ∨ j ∈ c
  let expand (n : Nat) (x : List Bool) : List Bool :=
    List.ofFn fun k : Fin ((4*n)*(4*n)) =>
      let i := k.val / (4*n)
      let j := k.val % (4*n)
      decide (i < j ∧ j < 3*n ∧ (i/3 = j/3 ∨
        (i%3 = j%3 ∧ x[i/3*n + j/3]? = some true)))
  let vcover (x : List Bool) : Prop :=
    ∃ (m : Nat) (c : List Nat), 0 < m ∧ x.length = m*m ∧
      c.Nodup ∧ 2*c.length ≤ m ∧ (∀ i ∈ c, i < m) ∧
      ∀ i < m, ∀ j < m, i < j → x[i*m+j]? = some true → i ∈ c ∨ j ∈ c
  ∀ (n : Nat) (x : List Bool), 0 < n → (vcover (expand n x) ↔ proper n x) := by
  intro edge proper chosen cover expand vcover
  have mem_chosen {n i : Nat} {f : Nat → Nat} :
      i ∈ chosen n f ↔ i < 3*n ∧ i%3 ≠ f (i/3) := by
    simp [chosen]
  have distinct (n : Nat) (f : Nat → Nat) : (chosen n f).Nodup :=
    List.nodup_range.filter _
  have size (n : Nat) (f : Nat → Nat) (hf : ∀ i, f i < 3) :
      (chosen n f).length = 2*n := by
    induction n with
    | zero => simp [chosen]
    | succ n ih =>
      unfold chosen at *
      rw [Nat.mul_succ, List.range_succ, List.range_succ, List.range_succ,
        List.filter_append, List.filter_append, List.filter_append,
        List.length_append, List.length_append, List.length_append, ih]
      have h : f n = 0 ∨ f n = 1 ∨ f n = 2 := by have := hf n; omega
      rcases h with a|a|a <;> simp [Nat.mul_add_div, a] <;> omega
  have forward {n : Nat} {x : List Bool} (h : proper n x) : cover n x := by
    obtain ⟨f,hf,hgood⟩ := h
    refine ⟨chosen n f, distinct n f, by rw [size n f hf]; omega, ?_, ?_⟩
    · intro i hi
      have := (mem_chosen.mp hi).1
      omega
    · intro i j hij h
      obtain ⟨hj, he⟩ := h
      rw [mem_chosen,mem_chosen]
      by_cases a : i%3 = f (i/3)
      · by_cases b : j%3 = f (j/3)
        · rcases he with same | ⟨eq,adj⟩
          · rw [same] at a
            omega
          · exact False.elim (hgood (i/3) (j/3) (by omega) (by omega) adj
              (a.symm.trans (eq.trans b)))
        · exact Or.inr ⟨hj,b⟩
      · exact Or.inl ⟨by omega,a⟩
  have reverse {n : Nat} {x : List Bool} (h : cover n x) : proper n x := by
    obtain ⟨c,_,budget,_,hit⟩ := h
    let f := fun i : Nat => if 3*i ∉ c then 0 else if 3*i+1 ∉ c then 1 else 2
    have hf : ∀ i, f i < 3 := by
      intro i
      unfold f
      split
      · omega
      · split <;> omega
    -- Two corners per triangle already belong to the cover.
    have sub : chosen n f ⊆ c := by
      intro v hv
      obtain ⟨hv,hne⟩ := mem_chosen.mp hv
      let i := v/3
      change v%3 ≠ f i at hne
      have di : i = v/3 := rfl
      have hi : i < n := by omega
      have e01 := hit (3*i) (3*i+1) (by omega) ⟨by omega, Or.inl (by omega)⟩
      have e02 := hit (3*i) (3*i+2) (by omega) ⟨by omega, Or.inl (by omega)⟩
      have e12 := hit (3*i+1) (3*i+2) (by omega) ⟨by omega, Or.inl (by omega)⟩
      have cases : v = 3*i ∨ v = 3*i+1 ∨ v = 3*i+2 := by omega
      unfold f at hne
      grind
    -- The budget leaves no room for the third corner.
    have omitted (i : Nat) : 3*i + f i ∉ c := by
      intro hin
      have fi := hf i
      have hn : 3*i + f i ∉ chosen n f := by
        rw [mem_chosen, show (3*i+f i)/3 = i by omega]
        omega
      have nd := List.nodup_cons.mpr ⟨hn,distinct n f⟩
      have ht := nd.length_le_of_subset (l₂ := c) (by
        intro v hv
        rcases List.mem_cons.mp hv with eq|ht
        · rw [eq]; exact hin
        · exact sub ht)
      rw [List.length_cons, size n f hf] at ht
      omega
    refine ⟨f,hf,?_⟩
    intro i j hij hj adj eq
    have fi := hf i
    have fj := hf j
    have e : edge n x (3*i+f i) (3*j+f j) := by
      unfold edge
      refine ⟨by omega, Or.inr ⟨by omega, ?_⟩⟩
      rw [show (3*i+f i)/3 = i by omega, show (3*j+f j)/3 = j by omega]
      exact adj
    exact omitted j ((hit _ _ (by omega : 3*i+f i < 3*j+f j) e).resolve_left (omitted i))
  have read {n i j : Nat} {x : List Bool} (h : i < j) (hj : j < 4*n) :
      (expand n x)[i*(4*n)+j]? = some true ↔ edge n x i j := by
    have hm : 0 < 4*n := by omega
    have bound : i*(4*n)+j < 4*n*(4*n) := by
      have hh := Nat.mul_le_mul_right (4*n) (by omega : i+1 ≤ 4*n)
      rw [Nat.succ_mul] at hh
      omega
    have quot : (i*(4*n)+j)/(4*n) = i := by
      rw [Nat.mul_comm i, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, Nat.add_zero]
    unfold expand
    rw [List.getElem?_ofFn]
    split
    case isFalse hbad => exact False.elim (hbad bound)
    simp only [quot, Nat.mul_add_mod_of_lt hj, Option.some.injEq, decide_eq_true_eq,
      h, true_and]
    rfl
  intro n x hn
  have len : (expand n x).length = (4*n)*(4*n) := List.length_ofFn
  constructor
  · rintro ⟨m,c,_,sq,nd,le,range,hit⟩
    have eq : m = 4*n := Nat.mul_self_inj.mp (sq.symm.trans len)
    subst m
    apply reverse
    refine ⟨c,nd,le,range,?_⟩
    intro i j hij e
    have hj := e.1
    exact hit i (by omega) j (by omega) hij ((read hij (by omega)).mpr e)
  · intro col
    obtain ⟨c,nd,le,range,hit⟩ := forward col
    refine ⟨4*n,c,by omega,len,nd,le,range,?_⟩
    intro i _ j hj hij he
    exact hit i j hij ((read hij hj).mp he)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1.H2 := by
  intro sim hard
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1.H2
  intro vcover D hD sound
  apply Classical.byContradiction
  intro miss
  obtain ⟨E,hE,computes⟩ := sim D hD
  apply hard
  refine ⟨E,hE,?_⟩
  intro n x hn hx
  rw [computes n x hn hx, ← bridge n x hn]
  constructor
  · exact sound _
  · intro hv
    apply Classical.byContradiction
    intro neg
    exact miss ⟨_,hv,by simpa only [Bool.not_eq_true] using neg⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R1_H2_R2

