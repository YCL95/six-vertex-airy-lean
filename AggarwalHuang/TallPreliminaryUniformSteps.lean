import AggarwalHuang.TallPreliminaryRoundedSequence

/-!
# Simultaneous local estimates at every rounded aspect in the iteration
-/

namespace AggarwalHuang

open Filter
open scoped Topology

noncomputable section

/-- All finitely many eventual estimates can be used simultaneously
at the actual aspect ratios, uniformly over the positive integer k. -/
theorem eventually_tallPreliminary_all_actualAspects {M : ℕ} (hM : M ≤ 258)
    {α β : ℝ} (hTerminal : 2*β-9/10 ≤ tallPreliminaryExponentAt α M)
    (P : Fin (M+1) → ℝ → Prop) (hP : ∀ j, ∀ᶠ A : ℝ in atTop, P j A) :
    ∀ᶠ L : ℝ in atTop, ∀ k : ℕ, 0 < k → ∀ j : Fin (M+1),
      P j (tallPreliminaryAspectSequence k L α β j.val) := by
  have hAll : ∀ᶠ A : ℝ in atTop, ∀ j : Fin (M+1), P j A := Filter.eventually_all.mpr hP
  obtain ⟨A₀,hA₀⟩ := eventually_atTop.mp hAll
  have hζ : 0 < (2:ℝ)^(-(250:ℤ)) := by positivity
  filter_upwards [(tendsto_rpow_atTop hζ).eventually_ge_atTop A₀,
    eventually_ge_atTop (1:ℝ)] with L hLarge hL
  intro k hk j
  exact hA₀ _ (hLarge.trans
    (tallPreliminaryAspectSequence_universal_lower hk hL hM hTerminal j.val (by omega))) j

end
end AggarwalHuang
