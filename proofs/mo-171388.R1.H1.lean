import OMAReductions.R_mo_171388_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_171388
open scoped Topology

theorem OMA.solution : OMA.R_mo_171388_R1.H1 := by
  classical
  intro n X _ _ A hA Y hY L hL
  obtain ⟨W, hW, hd⟩ := hY.t2_separation
  let V (a : Y) : Set X := W a ∩ (A a).source
  have ho (a : Y) : IsOpen (V a) := (hW a).2.inter (A a).open_source
  have hv (a : Y) : (a : X) ∈ V a := ⟨(hW a).1, hA.1 a⟩
  let U : Set X := ⋃ a : Y, V a
  have hu : IsOpen U := isOpen_iUnion ho
  have hsub : Y ⊆ U := fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hv ⟨x, hx⟩⟩
  -- On each disjoint piece, use the frame of the chart centered at its point of Y.
  let p (x : X) : X := if hx : x ∈ U then ((Set.mem_iUnion.mp hx).choose : Y) else x
  have hp (a : Y) {x : X} (hx : x ∈ V a) : p x = (a : X) := by
    have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨a, hx⟩
    let b : Y := (Set.mem_iUnion.mp hxU).choose
    have hb : x ∈ V b := (Set.mem_iUnion.mp hxU).choose_spec
    have he : (b : X) = (a : X) := by
      by_contra hn
      exact Set.disjoint_left.mp (hd b.property a.property hn) hb.1 hx.1
    simpa only [p, dif_pos hxU] using he
  refine ⟨U, fun i x => L (p x) i x, hu, hsub, ?_, ?_⟩
  · intro i x hx
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx.1
    have hh := hL.1 (a : X) i x hxa.2 hx.2
    refine ⟨?_, ?_⟩
    · simpa only [hp a hxa] using hh.1
    · have hh' : DifferentiableAt ℂ (fun z => L (a : X) i ((A a).symm z))
          (A a ((A i).symm (A i x))) := by
        simpa only [(A i).left_inv hx.2] using hh.2
      have ht := hh'.comp (A i x) (hA.2 i (a : X) x hx.2 hxa.2)
      apply ht.congr_of_eventuallyEq
      have hmem : ∀ᶠ z in 𝓝 (A i x), (A i).symm z ∈ V a := by
        have hpre : V a ∈ 𝓝 x := (ho a).mem_nhds hxa
        rw [← (A i).symm_map_nhds_eq hx.2] at hpre
        exact hpre
      filter_upwards [hmem] with z hz
      change L (p ((A i).symm z)) i ((A i).symm z) = _
      rw [hp a hz]
      change L (a : X) i ((A i).symm z) = L (a : X) i ((A a).symm (A a ((A i).symm z)))
      rw [(A a).left_inv hz.2]
  · intro i j x hx
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp hx.1.1
    simpa only [hp a hxa] using hL.2 (a : X) i j x hxa.2 hx.1.2 hx.2
