import OMAStatements.S_mo_180654

theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  intro X _ τ
  have hcoord : ∀ x : X, Continuous (fun s : TopologicalSpace.Closeds X => OMA.S_mo_180654.membership s x) := by
    intro x
    exact (continuous_apply x).comp (continuous_induced_dom (f := OMA.S_mo_180654.membership (X := X)))
  have hinj : Function.Injective (OMA.S_mo_180654.membership (X := X)) := by
    intro s t h
    ext x
    have := congrFun h x
    simpa [OMA.S_mo_180654.membership] using this
  have hemb : Topology.IsEmbedding (OMA.S_mo_180654.membership (X := X)) :=
    ⟨⟨rfl⟩, hinj⟩
  refine ⟨hemb.t2Space, ?_, ?_, ?_⟩
  · refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
    have h1 : Continuous (fun p : Bool × Bool => p.1 && p.2) := continuous_of_discreteTopology
    have h2 : Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        (OMA.S_mo_180654.membership st.1 x, OMA.S_mo_180654.membership st.2 x)) :=
      ((hcoord x).comp continuous_fst).prodMk ((hcoord x).comp continuous_snd)
    convert h1.comp h2 using 1
    funext st
    by_cases a : x ∈ (st.1 : Set X) <;> by_cases b : x ∈ (st.2 : Set X) <;> simp [OMA.S_mo_180654.membership, a, b]
  · refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
    have h1 : Continuous (fun p : Bool × Bool => p.1 || p.2) := continuous_of_discreteTopology
    have h2 : Continuous (fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
        (OMA.S_mo_180654.membership st.1 x, OMA.S_mo_180654.membership st.2 x)) :=
      ((hcoord x).comp continuous_fst).prodMk ((hcoord x).comp continuous_snd)
    convert h1.comp h2 using 1
    funext st
    by_cases a : x ∈ (st.1 : Set X) <;> by_cases b : x ∈ (st.2 : Set X) <;> simp [OMA.S_mo_180654.membership, a, b]
  · intro hT1
    constructor
    · intro h
      refine ⟨eq_bot_of_singletons_open fun x => ?_⟩
      have := h ⟨{x}, isClosed_singleton⟩
      simpa using this.isOpen_compl
    · intro hd s
      exact isClosed_discrete _
