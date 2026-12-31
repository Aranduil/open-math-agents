import OMAReductions.R_mo_150700_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-- Compare GLN, ArtinConjecture/SolubleLayers/ClassicalTheorems/Foundations/
-- ClassFieldTheory/Part02.lean (TC9.card_res). Here a neighbourhood of radius
-- one suffices and we keep the ring isomorphism.

open NumberField IsDedekindDomain IsLocalRing Topology
open IsDedekindDomain.HeightOneSpectrum

private theorem lift_approx {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, Valued.v (algebraMap K (v.adicCompletion K) (a : K) - x.val) < 1 := by
  have hn : {z : v.adicCompletion K | Valued.v (z - x.val) < 1} ∈ 𝓝 x.val := by
    refine Valued.mem_nhds.mpr ⟨1, ?_⟩
    intro y hy
    simpa only [Set.mem_ofPred_eq, Units.val_one, Valuation.restrict_lt_iff_lt_embedding,
      map_one] using hy
  obtain ⟨c, hc⟩ := (denseRange_algebraMap K v).mem_nhds hn
  change Valued.v (algebraMap K (v.adicCompletion K) c - x.val) < 1 at hc
  have hv : ∀ z : K, Valued.v (algebraMap K (v.adicCompletion K) z) = v.valuation K z :=
    valuedAdicCompletion_eq_valuation' v
  have hint : v.valuation K c ≤ 1 := by
    rw [← hv, ← sub_add_cancel (algebraMap K (v.adicCompletion K) c) x.val]
    exact Valuation.map_add_le _ hc.le x.2
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hint 1
  refine ⟨a, ?_⟩
  rw [← sub_add_sub_cancel _ (algebraMap K (v.adicCompletion K) c)]
  apply Valuation.map_add_lt _ _ hc
  rw [← map_sub, hv]
  exact ha

theorem OMA.solution : OMA.R_mo_150700_R1.H3 := by
  intro K _ _ v
  have hz (x : v.adicCompletionIntegers K) :
      residue _ x = 0 ↔ Valued.v (x : v.adicCompletion K) < 1 := by
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
      adicCompletionIntegers.isUnit_iff_valued_eq_one]
    exact ⟨lt_of_le_of_ne x.2, fun h => h.ne⟩
  let f : 𝓞 K →+* ResidueField (v.adicCompletionIntegers K) :=
    (residue _).comp (algebraMap _ _)
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨a, ha⟩ := lift_approx v x
    refine ⟨a, sub_eq_zero.mp ?_⟩
    rw [RingHom.comp_apply, ← map_sub, hz]
    exact ha
  have ker : RingHom.ker f = v.asIdeal := by
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, hz,
      ← valuation_lt_one_iff_mem (K := K), ← valuedAdicCompletion_eq_valuation]
    rfl
  rw [← ker]
  exact ⟨RingHom.quotientKerEquivOfSurjective sur⟩
