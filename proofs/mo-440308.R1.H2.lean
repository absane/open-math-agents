import OMAReductions.R_mo_440308_R1

-- Step mo-440308.R1.H2: hypothesis H2 of reduction mo-440308.R1
-- Credit: @absane

open Filter Topology

theorem OMA.solution : OMA.R_mo_440308_R1.H2 := by
  intro X _ _ f hS y hy
  obtain ⟨U, hUsub, hUo, hyU⟩ := mem_nhds_iff.mp hy
  have hC : IsClosed ({z | IsLocalMax f z} \ {y}) :=
    (hS.subset Set.sdiff_subset).isClosed
  have hV : ({z | IsLocalMax f z} \ {y})ᶜ ∈ 𝓝 y := hC.isOpen_compl.mem_nhds (by simp)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hUo.mem_nhds hyU, hV] with z hzU hzV hzne
  rcases (show f z ≤ f y from hUsub hzU).lt_or_eq with h | h
  · exact h
  · refine absurd ⟨?_, hzne⟩ hzV
    show IsLocalMax f z
    filter_upwards [hUo.mem_nhds hzU] with w hw
    rw [h]
    exact hUsub hw
