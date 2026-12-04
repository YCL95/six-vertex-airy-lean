import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Properness after restricting the base of a real-valued map
-/

namespace AggarwalHuang

open Set

theorem isProperMap_restrictPreimage_real {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} (hf : IsProperMap f) (S : Set ℝ) :
    IsProperMap (S.restrictPreimage f) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf.continuous.restrictPreimage,?_⟩
  intro K hK
  have hCompact := hf.isCompact_preimage (hK.image continuous_subtype_val)
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have hEq : (Subtype.val : (f ⁻¹' S) → X) '' (S.restrictPreimage f ⁻¹' K)=
      f ⁻¹' ((Subtype.val : S → ℝ) '' K) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨S.restrictPreimage f z,hz,rfl⟩
    · rintro ⟨y,hy,he⟩
      have hx : f x ∈ S := he ▸ y.prop
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      change S.restrictPreimage f ⟨x,hx⟩ ∈ K
      have hValue : S.restrictPreimage f ⟨x,hx⟩=y := Subtype.ext he.symm
      rwa [hValue]
  rw [hEq]
  exact hCompact

theorem isLocalHomeomorph_restrictPreimage_of_open {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {V : Set X} {S : Set Y}
    (hCont : Continuous f) (hf : IsLocalHomeomorphOn f V) (hS : IsOpen S)
    (hSub : f ⁻¹' S ⊆ V) : IsLocalHomeomorph (S.restrictPreimage f) := by
  have hU : IsOpen (f ⁻¹' S) := hS.preimage hCont
  have hIncl : IsLocalHomeomorph (Subtype.val : (f ⁻¹' S) → X) :=
    hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hComp : IsLocalHomeomorph (f ∘ (Subtype.val : (f ⁻¹' S) → X)) :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      (hf.comp hIncl.isLocalHomeomorphOn (fun z _ => hSub z.prop))
  have hCod : IsLocalHomeomorph (Subtype.val : S → Y) :=
    hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hComp' : IsLocalHomeomorph ((Subtype.val : S → Y) ∘ S.restrictPreimage f) := hComp
  exact hComp'.of_comp hCod hCont.restrictPreimage

end AggarwalHuang
