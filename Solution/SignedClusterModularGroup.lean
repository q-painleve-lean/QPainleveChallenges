/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
import Challenge.SignedClusterModularGroup.Definitions
import QPainleve.Algebra.Cluster.Word.Qsf
import QPainleve.Algebra.Cluster.Word.Reindex
import QPainleve.Algebra.Field.Reference
import QPainleve.AlgebraicGeometry.Chow.RationalSurface.Basic
import QPainleve.Geometry.Toric.Fan.Boundary.ContractedNumbering
import QPainleve.Geometry.Toric.Fan.Boundary.OrderedContraction
import QPainleve.Geometry.Toric.Fan.CyclicOrder.Construction
import QPainleve.Geometry.Toric.Fan.CyclicOrder.Survivors
import QPainleve.Geometry.Toric.Fan.Picard.Contraction.Numbered
import QPainleve.SignedClusterModularGroup.Realization.Presentation.Group
import QPainleve.SignedClusterModularGroup.Realization.Presentation.Reference
import QPainleve.SignedClusterModularGroup.Realization.Surface.Numerics
import QPainleve.SignedClusterModularGroup.Realization.Surface.PrimeClass

/-!
# Solutions: cluster modular groups of a toric presentation

The proofs compare the challenge’s substitutions and Picard lattice with a single marked
toric model in QPainleve.
-/

noncomputable section

namespace QPainleveChallenge.Toric

open TauCeti Matrix

/-! ## Comparison with the cyclic-ray model -/

open QPainleve QPainleve.Cluster QPainleve.SignedClusterModularGroup
open TauCeti.Toric TauCeti.Toric.Fan LinearMap Module

private def coords {r : ℕ} (u : ZMod r → ℤ × ℤ) (j : ZMod r) : Fin 2 → ℤ :=
  ![(u j).1, (u j).2]

private theorem coords_det {r : ℕ} (u : ZMod r → ℤ × ℤ) (j k : ZMod r) :
    (Pi.basisFun ℤ (Fin 2)).detDualEquiv (coords u j) (coords u k) = det (u j) (u k) := by
  rw [Basis.detDualEquiv_pi_basisFun]
  rfl

private theorem gram_eq_numbered {r : ℕ} [NeZero r] (u : ZMod r → ℤ × ℤ) (I : Type)
    [DecidableEq I] :
    gram (I := I) u = Fan.numberedInternalBlowupGram I (coords u) := by
  ext (a | a) (b | b) <;>
    simp only [gram, Fan.numberedInternalBlowupGram_def, toricBoundarySelfIntersection_apply,
      selfIntersectionDefect, Matrix.det_fin_two_of, det, coords, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.of_apply]
  all_goals split_ifs <;> ring

private theorem relations_eq_span {r : ℕ} (u : ZMod r → ℤ × ℤ) (I : Type) :
    relations u I = Submodule.span ℤ (Set.range fun a : Fin 2 ↦
      Sum.elim (fun j ↦ coords u j a) (0 : I → ℤ)) := by
  rw [relations]
  congr 1
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
  simp only [coords, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]

private theorem contract_eq_projections {r : ℕ} [NeZero r] (u : ZMod r → ℤ × ℤ)
    {I : Type} [Fintype I] [DecidableEq I] (c : List (ZMod r)) (D : ZMod r → V (r := r) I) :
    contract u c D =
      ((form₀ u I).projectOffNegOnes (c.map D) ∘ D,
        (form₀ u I).orthogonalizeNegOnes (c.map D)) := by
  induction c generalizing D with
  | nil => simp [contract]
  | cons j c ih =>
    simp only [contract, ih, List.map_cons, LinearMap.BilinForm.projectOffNegOnes_cons,
      LinearMap.BilinForm.orthogonalizeNegOnes_cons, List.map_map]
    have hstep : contractStep u D j = (form₀ u I).projectOffNegOne (D j) ∘ D := by
      funext k
      simp only [contractStep, Function.comp_apply, BilinForm.projectOffNegOne_apply]
    rw [hstep]
    rfl

private theorem remaining_eq_survivingRayIndices {r : ℕ} [NeZero r] (c : List (ZMod r)) :
    remaining c = (survivingRayIndices c).sort.map (ZMod.finEquiv r) := by
  have he (k : Fin r) : (k.val : ZMod r) = ZMod.finEquiv r k := by
    cases r with
    | zero => exact k.elim0
    | succ r => exact (Fin.ext (ZMod.val_natCast_of_lt k.isLt))
  have hsort : ((List.finRange r).filter fun j ↦ ZMod.finEquiv r j ∉ c) =
      (survivingRayIndices c).sort := by
    apply List.SortedLT.eq_of_mem_iff
    · exact ((List.sortedLT_finRange r).pairwise.filter _).sortedLT
    · exact (survivingRayIndices c).sortedLT_sort
    · intro j
      simp
  simp only [remaining, bind_pure_comp]
  change (((List.finRange r).map Fin.val).map fun t : ℕ ↦ (t : ZMod r)).filter
    (· ∉ c) = _
  rw [List.map_map, List.filter_map, ← hsort]
  exact congrArg (fun g ↦ ((List.finRange r).filter fun j ↦ g j ∉ c).map g) (funext he)

private theorem seedMatrix_eq {r : ℕ} [NeZero r] {I : Type} [DecidableEq I]
    (u : ZMod r → ℤ × ℤ) (ρ : I → ZMod r) :
    (SkewExchangeMatrix.ofChargeCoordinates (coords u ∘ ρ)).val = exchangeMatrix u ρ := by
  apply ExchangeMatrix.ext
  · ext i j
    exact ((SkewExchangeMatrix.ofChargeCoordinates (coords u ∘ ρ)).val_matrix_apply_swap j i).trans
      (by rw [SkewExchangeMatrix.ofChargeCoordinates_matrix_apply]; rfl)
  · exact (SkewExchangeMatrix.ofChargeCoordinates (coords u ∘ ρ)).property

/-! ## Loop substitutions -/

section LoopComparison

open CategoryTheory Quiver MulOpposite

variable {I : Type} [DecidableEq I]

private def letterGenerator : Letter I → Generator I
  | .mutation i => .mutate i
  | .inversion => .invert

private theorem generator_apply (l : Letter I) (s : YSeed I (Qsf I)) :
    (letterGenerator l).ySeed s = l.apply s := by
  cases l with
  | mutation i => simp [letterGenerator, Letter.apply]
  | inversion =>
    rw [letterGenerator, Generator.ySeed_invert]
    apply YSeed.ext
    · funext i
      simp [Letter.apply]
    · apply ExchangeMatrix.ext <;> simp [Letter.apply, negExchangeMatrix]

private theorem fold_generators (w : List (Letter I)) (s : YSeed I (Qsf I)) :
    (w.map letterGenerator).foldl (fun t g ↦ g.ySeed t) s = applyWord s w := by
  simp only [applyWord, List.foldl_map, generator_apply]

omit [DecidableEq I] in
private theorem invert_mem_generators (w : List (Letter I)) :
    Generator.invert ∈ w.map letterGenerator ↔ Letter.inversion ∈ w := by
  simp only [List.mem_map]
  exact ⟨by rintro ⟨l, hl, h⟩; cases l <;> simp_all [letterGenerator],
    fun h ↦ ⟨_, h, rfl⟩⟩

private theorem inversionCount_eq_zero_iff {E E' : SkewExchangeMatrix I} (w : Word E E') :
    w.inversionCount = 0 ↔ Generator.invert ∉ w.generators := by
  induction w with
  | nil => simp
  | cons w g ih =>
    simp only [Path.inversionCount_cons, Nat.add_eq_zero_iff, ih, Generator.inversionCount_eq_zero,
      Path.generators_cons, List.mem_append, List.mem_singleton, not_or]
    exact and_congr_right fun _ ↦ ne_comm

/-- Move intermediate relabellings to the end of the word, preserving inversion-freeness. -/
private theorem exists_terminal_relabel (gs : List (Generator I)) (s : YSeed I (Qsf I)) :
    ∃ (w : List (Letter I)) (τ : Equiv.Perm I),
      gs.foldl (fun t g ↦ g.ySeed t) s = (applyWord s w).reindex τ.symm ∧
      (Letter.inversion ∈ w ↔ Generator.invert ∈ gs) := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨[], Equiv.refl I, by simp [applyWord], by simp⟩
  | append_singleton gs g ih =>
    obtain ⟨w, τ, hw, hi⟩ := ih
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, hw]
    cases g with
    | mutate i =>
      refine ⟨w ++ [.mutation (τ i)], τ, ?_, by simp [hi]⟩
      simpa [applyWord, List.foldl_append, ← generator_apply, letterGenerator] using
        (Generator.ySeed_reindex (.mutate (τ i)) τ.symm (applyWord s w))
    | invert =>
      refine ⟨w ++ [.inversion], τ, ?_, by simp⟩
      simp [applyWord, List.foldl_append, ← generator_apply, letterGenerator]
    | permute σ =>
      exact ⟨w, σ.trans τ, by simp [Equiv.symm_trans, YSeed.reindex_reindex], by simp [hi]⟩

variable (k : Type) [Field k] [CharZero k] (E : SkewExchangeMatrix I)

private abbrev qsfPullback : signedLoopPullbacks k E →* Function.End (Qsf I) :=
  (signedLoopSubstitutions E).subtype.comp (signedLoopPullbacksQsfMulEquiv k E).toMonoidHom

private theorem qsfPullback_injective : Function.Injective (qsfPullback k E) :=
  Subtype.val_injective.comp (signedLoopPullbacksQsfMulEquiv k E).injective

private theorem qsfPullback_word (w : Word E E) (x : Qsf I) :
    qsfPullback k E ((signedClusterModularGroupMap k E (End.of w)).unop) x =
      Qsf.eval (w.ySeed (initialSeed E.val)).coefficient x :=
  signedLoopPullbacksQsfMulEquiv_apply_loop k E w x

private theorem pullback_has_loop (w : Word E E) :
    ∃ l, IsLoopPullback E.val l (qsfPullback k E
      (signedClusterModularGroupMap k E (End.of w)).unop) ∧
      (Letter.inversion ∉ l ↔ w.inversionCount = 0) := by
  obtain ⟨l, τ, h, hi⟩ := exists_terminal_relabel w.generators (initialSeed E.val)
  have hs := (w.ySeed_eq_foldl_generators (initialSeed E.val)).trans h
  refine ⟨l, ⟨τ, fun i j ↦ ?_, fun x ↦ ?_⟩, ?_⟩
  · have he := w.ySeed_exchangeMatrix (initialSeed E.val) rfl
    rw [hs, YSeed.reindex_exchangeMatrix] at he
    simpa using congrArg (fun e : ExchangeMatrix (Function.Embedding.refl I) ↦ e.matrix i j) he
  · rw [qsfPullback_word, hs]
    congr 2
  · rw [hi, inversionCount_eq_zero_iff]

private theorem loop_has_pullback {l : List (Letter I)} {f : Function.End (Qsf I)}
    (hf : IsLoopPullback E.val l f) :
    ∃ w : Word E E, qsfPullback k E (signedClusterModularGroupMap k E (End.of w)).unop = f ∧
      (w.inversionCount = 0 ↔ Letter.inversion ∉ l) := by
  obtain ⟨τ, hclose, hval⟩ := hf
  let gs := l.map letterGenerator
  let p := Generator.wordOfList E (gs ++ [.permute τ])
  have hp : p.1 = E := (Generator.wordOfList_append_permute_fst_eq_iff
    E gs τ (initialSeed E.val) rfl).mpr (by simpa only [gs, fold_generators] using hclose)
  let w := p.2.cast rfl hp
  have hgs : w.generators = gs ++ [.permute τ] := by
    simp only [w, Path.generators_cast, p, Generator.generators_wordOfList]
  refine ⟨w, ?_, ?_⟩
  · funext x
    rw [qsfPullback_word, Path.ySeed_eq_foldl_generators, hgs, hval]
    simp only [gs, List.foldl_append, List.foldl_cons, List.foldl_nil, fold_generators,
      Generator.ySeed_permute]
    congr 2
  · rw [inversionCount_eq_zero_iff, hgs]
    simp [gs, invert_mem_generators]

private abbrev unsignedQsfPullback : unsignedLoopPullbacks k E →* Function.End (Qsf I) :=
  (qsfPullback k E).comp (Subgroup.inclusion (unsignedLoopPullbacks_le_signedLoopPullbacks k E))

private def closureEquivOfRange {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) (hf : Function.Injective f) {P : Submonoid N} (h : MonoidHom.mrange f = P) :
    M ≃* P :=
  (MulEquiv.ofBijective f.mrangeRestrict
    ⟨fun _ _ hxy ↦ hf (congrArg (fun z : MonoidHom.mrange f ↦ (z : N)) hxy),
      MonoidHom.mrangeRestrict_surjective f⟩).trans (MulEquiv.submonoidCongr h)

private def signedQsfEquiv : signedLoopPullbacks k E ≃* SignedClusterModularGroup E.val := by
  have h : MonoidHom.mrange (qsfPullback k E) = SignedClusterModularGroup E.val := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      obtain ⟨w, hw⟩ := (mem_signedLoopPullbacks_iff k E g.val).mp g.property
      have hg : (signedClusterModularGroupMap k E (End.of w)).unop = g := Subtype.ext hw
      obtain ⟨l, hl, -⟩ := pullback_has_loop k E w
      exact Submonoid.subset_closure ⟨l, hg ▸ hl⟩
    · apply Submonoid.closure_le.mpr
      rintro f ⟨l, hl⟩
      obtain ⟨w, hw, -⟩ := loop_has_pullback k E hl
      exact ⟨_, hw⟩
  exact closureEquivOfRange (qsfPullback k E) (qsfPullback_injective k E) h

private def unsignedQsfEquiv : unsignedLoopPullbacks k E ≃* UnsignedClusterModularGroup E.val := by
  have h : MonoidHom.mrange (unsignedQsfPullback k E) = UnsignedClusterModularGroup E.val := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      obtain ⟨w, hinv, hw⟩ := (mem_unsignedLoopPullbacks_iff k E g.val).mp g.property
      have hg : (signedClusterModularGroupMap k E (End.of w)).unop =
          Subgroup.inclusion (unsignedLoopPullbacks_le_signedLoopPullbacks k E) g := Subtype.ext hw
      obtain ⟨l, hl, hsign⟩ := pullback_has_loop k E w
      refine Submonoid.subset_closure ⟨l, hsign.mpr hinv, ?_⟩
      change IsLoopPullback E.val l (qsfPullback k E
        (Subgroup.inclusion (unsignedLoopPullbacks_le_signedLoopPullbacks k E) g))
      rwa [← hg]
    · apply Submonoid.closure_le.mpr
      rintro f ⟨l, hinv, hl⟩
      obtain ⟨w, hw, hsign⟩ := loop_has_pullback k E hl
      let g : unsignedLoopPullbacks k E :=
        ⟨w.xPullback k, (mem_unsignedLoopPullbacks_iff k E _).mpr ⟨w, hsign.mpr hinv, rfl⟩⟩
      exact ⟨g, hw⟩
  exact closureEquivOfRange (unsignedQsfPullback k E)
    ((qsfPullback_injective k E).comp
      (Subgroup.inclusion_injective (unsignedLoopPullbacks_le_signedLoopPullbacks k E))) h

end LoopComparison

/-! ## The Picard form and surviving boundary -/

private theorem quotient_form_pullback {r : ℕ} [NeZero r] {I : Type} [Fintype I]
    [DecidableEq I] (u : ZMod r → ℤ × ℤ) (hu : IsSmoothCompleteFan u) :
    (picBlowupForm (I := I) u hu).compl₁₂ (relations u I).mkQ (relations u I).mkQ =
      form₀ u I := by
  ext x y
  exact rfl

private theorem pic_eq_orthogonal_span {r : ℕ} [NeZero r] {I : Type} [Fintype I]
    [DecidableEq I] (u : ZMod r → ℤ × ℤ) (ρ : I → ZMod r) (hu : IsSmoothCompleteFan u)
    (c : List (ZMod r)) :
    pic u ρ hu c = (picBlowupForm u hu).orthogonal
      (Submodule.span ℤ {x | x ∈ c.map fun j ↦ (relations u I).mkQ (blowupBoundary ρ j)}) := by
  let B := picBlowupForm (I := I) u hu
  let q := (relations u I).mkQ
  have hpair (x y : V (r := r) I) : B (q x) (q y) = form₀ u I x y :=
    LinearMap.liftQ₂_mk ..
  have hF : (form₀ u I).IsSymm :=
    Matrix.isSymm_toBilin'_iff_isSymm.mpr (by ext x y; exact gram_comm u y x)
  have hB : B.IsSymm := by
    constructor
    intro x y
    obtain ⟨x, rfl⟩ := (relations u I).mkQ_surjective x
    obtain ⟨y, rfl⟩ := (relations u I).mkQ_surjective y
    rw [hpair, hpair, hF.eq]
  have hclasses : contractedClasses u ρ c =
      (form₀ u I).orthogonalizeNegOnes (c.map (blowupBoundary ρ)) :=
    congrArg Prod.snd (contract_eq_projections u c (blowupBoundary ρ))
  have hmap := (form₀ u I).map_orthogonalizeNegOnes q hpair (c.map (blowupBoundary ρ))
  rw [← hclasses, List.map_map] at hmap
  have hspan := B.span_orthogonalizeNegOnes (c.map (q ∘ blowupBoundary ρ))
  rw [← hmap] at hspan
  change pic u ρ hu c = B.orthogonal (Submodule.span ℤ {x | x ∈ c.map (q ∘ blowupBoundary ρ)})
  rw [← hspan]
  ext x
  simp only [pic, B, q, BilinForm.orthogonal, Submodule.mem_orthogonalBilin_span,
    Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro h y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact (hB.eq (q z) x).trans (h z hz)
  · intro h z hz
    exact (hB.eq x (q z)).trans (h (List.mem_map_of_mem hz))

private theorem getD_remaining_eq {r : ℕ} [NeZero r] (c : List (ZMod r))
    (j : Fin (survivingRayIndices c).card) :
    (remaining c).getD j.val 0 = ZMod.finEquiv r ((survivingRayIndices c).orderEmbOfFin rfl j) := by
  have hk : j.val < (survivingRayIndices c).sort.length := by simp
  rw [remaining_eq_survivingRayIndices, Finset.orderEmbOfFin_apply,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some]
  rfl

private theorem target_numerics {r : ℕ} [NeZero r] {I : Type} [Fintype I] [DecidableEq I]
    (u : ZMod r → ℤ × ℤ) (ρ : I → ZMod r) (c : List (ZMod r))
    [NeZero (survivingRayIndices c).card] :
    let n := (survivingRayIndices c).card
    let j := ZMod.finEquiv r ∘ (survivingRayIndices c).orderEmbOfFin rfl ∘ (ZMod.finEquiv n).symm
    ∑ k, finalBoundary u ρ c (j k) = delta u ρ c := by
  intro n j
  rw [← (ZMod.finEquiv n).toEquiv.sum_comp (fun k ↦ finalBoundary u ρ c (j k)),
    ← Fin.sum_ofFn, List.ofFn_eq_map, delta, remaining_eq_survivingRayIndices,
    ← Finset.listMap_orderEmbOfFin_finRange _ (rfl : (survivingRayIndices c).card = n)]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  exact congrArg (finalBoundary u ρ c ∘ ZMod.finEquiv r ∘ (survivingRayIndices c).orderEmbOfFin rfl)
    ((ZMod.finEquiv n).symm_apply_apply k)

/-! ## Comparison on a marked toric model -/

open AlgebraicGeometry CategoryTheory Quiver MulOpposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.BlowupTower
open QPainleve.CharacterTorus QPainleve.SignedClusterModularGroup.GeometricRealization
open AlgebraicGeometry.Scheme TauCeti.AlgebraicGeometry.LineBundleClass

local notation "k₀" => QPainleve.ReferenceField
local notation "S" => Spec (CommRingCat.of k₀)
local notation "b₂" => Pi.basisFun ℤ (Fin 2)

private theorem unsigned_reindex_mem {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (E : SkewExchangeMatrix ι) (e : ι ≃ κ) {f : _}
    (hf : f ∈ unsignedLoopPullbacks k₀ E) :
    (xReindex k₀ e).autCongr f ∈ unsignedLoopPullbacks k₀ (E.reindex e) := by
  obtain ⟨w, hw, rfl⟩ := (mem_unsignedLoopPullbacks_iff k₀ E f).mp hf
  have hmap : (xReindex k₀ e).autCongr (w.xPullback k₀) =
      ((SkewExchangeMatrix.reindexPrefunctor e).mapPath w).xPullback k₀ := by
    ext x
    apply (xReindex k₀ e.symm).injective
    have h := DFunLike.congr_fun (w.xPullback_reindex k₀ e) x
    simp only [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, xReindex_symm] at h ⊢
    simpa only [← xReindex_symm k₀ e, AlgEquiv.symm_apply_apply] using h.symm
  exact (mem_unsignedLoopPullbacks_iff k₀ (E.reindex e) _).mpr
    ⟨_, (Path.inversionCount_reindex e w).trans hw, hmap.symm⟩

private def unsignedReindex {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (E : SkewExchangeMatrix ι) (e : ι ≃ κ) :
    unsignedLoopPullbacks k₀ E ≃* unsignedLoopPullbacks k₀ (E.reindex e) := by
  have hmap : (unsignedLoopPullbacks k₀ E).map (xReindex k₀ e).autCongr.toMonoidHom =
      unsignedLoopPullbacks k₀ (E.reindex e) := by
    ext f
    rw [Subgroup.mem_map_equiv]
    constructor
    · intro h
      exact (xReindex k₀ e).autCongr.apply_symm_apply f ▸ unsigned_reindex_mem E e h
    · intro h
      rw [AlgEquiv.autCongr_symm, xReindex_symm]
      simpa only [SkewExchangeMatrix.reindex_trans, Equiv.self_trans_symm,
        SkewExchangeMatrix.reindex_refl] using unsigned_reindex_mem (E.reindex e) e.symm h
  exact TauCeti.Subgroup.congrOfMapEq (xReindex k₀ e).autCongr hmap

private abbrev numberedRay {r n : ℕ} [NeZero r] [NeZero n] (f : Fin n ↪o Fin r) :
    ZMod n → ZMod r :=
  ZMod.finEquiv r ∘ f ∘ (ZMod.finEquiv n).symm

section NumberedContraction

variable {r n d : ℕ} [NeZero r] [NeZero n] {I : Type} [Fintype I] [DecidableEq I]
  (u : ZMod r → ℤ × ℤ) (ρ : I → ZMod r) (c : List (ZMod r))

set_option maxHeartbeats 800000 in
/-- Use one marked reference fiber for the two Picard group comparisons. -/
private theorem compare_numbered_contraction
    (hr : r = n + d) (hd : c.length = d)
    (f : Fin n ↪o Fin r) (hf : ∀ k : Fin r, k ∈ Set.range f ↔ ZMod.finEquiv r k ∉ c)
    (hu : IsSmoothCompleteFan u) (hc : IsContraction u ρ c) :
    let E := SkewExchangeMatrix.ofChargeCoordinates (coords u ∘ ρ)
    let F := form₀ u I
    let a := c.map (blowupBoundary ρ)
    (∀ x ∈ F.orthogonalizeNegOnes a, F x x = -1) →
    (∀ k, F.projectOffNegOnes a (blowupBoundary ρ k) = finalBoundary u ρ c k) →
    (∃ y, F (∑ k, finalBoundary u ρ c (numberedRay f k)) y = 1) →
    (∀ k, 0 ≤ F (∑ i, finalBoundary u ρ c (numberedRay f i))
      (finalBoundary u ρ c (numberedRay f k))) →
    F (∑ k, finalBoundary u ρ c (numberedRay f k))
      (∑ k, finalBoundary u ρ c (numberedRay f k)) = 0 →
    ∃ D' : ZMod n → pic u ρ hu c,
      (∀ k, (D' k).val = (relations u I).mkQ (finalBoundary u ρ c (numberedRay f k))) ∧
      Nonempty (signedLoopPullbacks k₀ E ≃* QPainleve.signedBoundaryIsometryGroup
        (picForm u ρ hu c) D') ∧
      Nonempty (unsignedLoopPullbacks k₀ E ≃* QPainleve.boundaryRotationGroup
        (picForm u ρ hu c) D') := by
  subst r
  intro E F a hs hpull hp hn hz
  let B := picBlowupForm (I := I) u hu
  let P := B.orthogonal (Submodule.span ℤ
    {x | x ∈ c.map fun k ↦ (relations u I).mkQ (blowupBoundary ρ k)})
  have hP : P = pic u ρ hu c := (pic_eq_orthogonal_span u ρ hu c).symm
  suffices ∃ D' : ZMod n → P,
      (∀ k, (D' k).val = (relations u I).mkQ (finalBoundary u ρ c (numberedRay f k))) ∧
      Nonempty (signedLoopPullbacks k₀ E ≃* QPainleve.signedBoundaryIsometryGroup
        (B.restrict P) D') ∧
      Nonempty (unsignedLoopPullbacks k₀ E ≃* QPainleve.boundaryRotationGroup
        (B.restrict P) D') by
    unfold picForm
    rw [← hP]
    exact this
  have hdet (k : ZMod (n + d)) : (b₂).detDualEquiv (coords u k) (coords u (k + 1)) = 1 :=
    (coords_det u k (k + 1)).trans (hu.det_succ k)
  obtain ⟨Φ, hΦ, hcomplete, v, hv, hcone⟩ :=
    Fan.exists_fan_of_cyclic_rays (coords u) hdet hu.winding
  let : Nonempty Φ.cones := hcomplete.nonempty_cones
  have hpos (k : ZMod (n + d)) :
      (b₂).detDualEquiv (v k).primitiveGenerator (v (k + 1)).primitiveGenerator = 1 ∧
        ∃ σ : Φ.cones, (v k).toCone ≤ σ ∧ (v (k + 1)).toCone ≤ σ :=
    ⟨by simpa only [hv] using hdet k,
      ⟨⟨_, hcone k⟩, Subtype.coe_le_coe.mp le_sup_left, Subtype.coe_le_coe.mp le_sup_right⟩⟩
  let o := (Fintype.equivFin I).symm
  -- The ordered blowup tower allows repeated centers on a ray.
  let center : Point (Over.mk (structureMap k₀ (Fin (Fintype.card I) → ℤ))) :=
    centerPoint (fun _ ↦ 1)
  let parameters (k : Fin (Fintype.card I)) : k₀ˣ :=
    pointsEquiv k₀ _ ⟨Over.Hom.left center, Over.w center⟩ (Multiplicative.ofAdd (Pi.single k 1))
  have hcoords (k : ZMod (n + d)) : (b₂).repr (v k).primitiveGenerator = coords u k := by
    funext t
    simp [hv]
  have hstrict : Fan.numberedStrictBoundaryCoefficients ρ = blowupBoundary ρ := rfl
  have hgram : form₀ u I = Matrix.toBilin' (Fan.numberedInternalBlowupGram I (coords u)) :=
    congrArg Matrix.toBilin' (gram_eq_numbered u I)
  obtain ⟨X, z, hi, hprojective, hsmooth, hrat, D, hD, hpreD, _, W, T, e, hT, he, hsupp, hsurv, _⟩ :=
    Fan.exists_numbered_contraction_of_square_neg_one k₀ b₂ hΦ hcomplete v o ρ parameters
      hpos c hc.nodup hc.length_lt (by simpa only [hcoords, ← hgram, hstrict, F, a] using hs)
  revert hsurv hsupp he hT e T
  rw [hd]
  intro T e hT he hsupp hsurv _
  let : X.Over S := ⟨z⟩
  let : IsIntegral X := hi
  let : X.IsProjectiveOver k₀ := hprojective
  let : SmoothOfRelativeDimension 2 (X ↘ S) := hsmooth
  let : Scheme.IsRationalOver (X ↘ S) := hrat
  let : PrestableFamily (D.subscheme ↘ S) := hpreD
  let : IsNoetherian X := isNoetherian_of_finiteType (X ↘ S)
  let := (X ↘ S).uniqueFactorizationMonoid_stalk_of_smoothOfRelativeDimension_two
  let : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  obtain ⟨htor, C, A, g, hC, hker, hg, hgOver, hsub, hj⟩ :=
    Fan.exists_oriented_numbering_of_contracted_toric_boundary k₀ hΦ hcomplete b₂ (v ∘ ρ ∘ o)
      parameters v hT.isClosedPointTower e hpos he hsupp hD f
      (fun k ↦ (hsurv (ZMod.finEquiv _ k)).trans (hf k).symm)
  let : PrestableFamily ((Φ.toricBoundaryIdeal k₀ (inferInstance : Nonempty Φ.cones)).subscheme ↘
    S) := htor
  let : g.IsOver S := hgOver
  let : IsModification (e.hom ≫ T.toBase) :=
    Fan.isModification_orderedContraction k₀ hΦ b₂ (v ∘ ρ ∘ o) parameters hT e
  let ray := Fan.contractedBoundaryRayEmbedding k₀ hΦ b₂ (v ∘ ρ ∘ o) parameters
    (e.hom ≫ T.toBase) hsupp
  have hprime (k : ZMod n) : ray (A.boundaryPrimeEquiv hD k) = v (numberedRay f k) :=
    (Fan.contractedBoundaryRayEmbedding_eq_iff k₀ hΦ b₂ (v ∘ ρ ∘ o) parameters
      _ hsupp _ _).mpr (by
        simpa only [numberedRay, Function.comp_apply, RingEquiv.apply_symm_apply] using
          hj ((ZMod.finEquiv n).symm k))
  have hremoved (k : ZMod (n + d)) : k ∈ c ↔ v k ∉ Set.range ray := by
    rw [Fan.mem_range_contractedBoundaryRayEmbedding_iff, hsurv]
    exact not_not.symm
  have hpair (x y : V (r := n + d) I) :
      B ((relations u I).mkQ x) ((relations u I).mkQ y) = F x y := rfl
  have ha : a.map (relations u I).mkQ =
      c.map (fun k ↦ (relations u I).mkQ (blowupBoundary ρ k)) := List.map_map ..
  have hs' : ∀ x ∈ B.orthogonalizeNegOnes (a.map (relations u I).mkQ), B x x = -1 := by
    rw [← F.map_orthogonalizeNegOnes (relations u I).mkQ hpair]
    simpa only [List.forall_mem_map, hpair] using hs
  have hpro (k : ZMod (n + d)) :
      (relations u I).mkQ (finalBoundary u ρ c k) =
        B.projectOffNegOnes (a.map (relations u I).mkQ)
          ((relations u I).mkQ (blowupBoundary ρ k)) :=
    (congrArg (relations u I).mkQ (hpull k).symm).trans
      (F.map_projectOffNegOnes (relations u I).mkQ hpair a (blowupBoundary ρ k))
  obtain ⟨μ, hμ⟩ := Fan.exists_numberedContractedPicardIsometry k₀ b₂ hΦ hcomplete v o ρ parameters
    hT e he hsupp hpos B (by simpa only [hcoords] using relations_eq_span u I)
      (by
        rw [show (fun j ↦ ⇑((b₂).repr (v j).primitiveGenerator)) = coords u from funext hcoords]
        exact (quotient_form_pullback (I := I) u hu).trans hgram)
      c hremoved
      (by simpa only [ha, ← hstrict] using hs')
  change (B.restrict P).IsometryEquiv (Chow.intersectionBilinForm k₀ X) at μ
  let D' : ZMod n → P := fun k ↦ μ.symm (Additive.ofMul (primeDivisorClass (D.boundaryPrimeEmbedding
    (A.boundaryPrimeEquiv hD k))))
  have hD' (k : ZMod n) :
      (D' k).val = (relations u I).mkQ (finalBoundary u ρ c (numberedRay f k)) := by
    have h := hμ (A.boundaryPrimeEquiv hD k)
    rw [hprime, Equiv.symm_apply_apply] at h
    exact h.trans (by simpa only [ha, ← hstrict] using (hpro (numberedRay f k)).symm)
  have hE := Fan.reindex_ofChargeCoordinates_eq_rayExchangeMatrix b₂ (v ∘ ρ ∘ o) o
    (c := coords u ∘ ρ) (fun k ↦ hcoords (ρ (o k)))
  subst v
  obtain ⟨R, _, hfan, hrays⟩ :=
    exists_marked_reference_fiber_of_numbered_model A μ hΦ _ center hcomplete hT e he hker C g hg
      hsub hpos
  have hmatrix : E.reindex o.symm = R.exchangeMatrix := by
    refine hE.trans ?_
    cases hfan
    change R.presentation.rays = _ at hrays
    change Fan.rayExchangeMatrix b₂ _ = Fan.rayExchangeMatrix b₂ R.presentation.rays
    rw [hrays]
  let M := R.markedSurface
  let hM := M.isEffectiveCartier_boundaryIdeal
  have hclass : M.boundaryClass hM = D' :=
    funext (MarkedSurface.boundaryClass_ofBoundary D A μ R.evaluation hD)
  let : (Chow.intersectionBilinForm k₀ X).IsPerfPair :=
    Chow.isPerfPair_intersectionBilinForm_of_isRationalOver k₀ X
  let : (B.restrict P).IsPerfPair :=
    LinearMap.IsPerfPair.congr (Chow.intersectionBilinForm k₀ X)
      μ.toLinearEquiv μ.toLinearEquiv (B.restrict P)
      (LinearMap.ext₂ fun x y ↦ (LinearMap.compl₁₂_apply ..).trans (μ.symm.map_app y x))
  let inc : B.restrict P →bᵢ B := ⟨P.subtype, fun _ _ ↦ rfl⟩
  let q : F →bᵢ B := ⟨(relations u I).mkQ, hpair⟩
  obtain ⟨hp, hn, hz⟩ := (M.primitive_nef_square_zero_iff_of_isometry hM inc q
    (relations u I).mkQ_surjective (finalBoundary u ρ c ∘ numberedRay f)
    (fun k ↦ (hD' k).symm.trans (congrArg inc (congrFun hclass k).symm))).mpr ⟨hp, hn, hz⟩
  obtain ⟨G, _⟩ := R.presentation.exists_picardGroupEquivs_of_nodal_model R.hasNodalModel
    (Fan.rayExchangeMatrix_matrix b₂ R.presentation.rays) hp hn hz
  refine ⟨D', hD', ?_⟩
  rw [← hclass]
  -- The same Picard comparison supplies the unsigned equivalence through its sign kernel.
  let signedMatrix := MulEquiv.subgroupCongr (congrArg (signedLoopPullbacks k₀) hmatrix)
  let unsignedMatrix := MulEquiv.subgroupCongr (congrArg (unsignedLoopPullbacks k₀) hmatrix)
  exact ⟨⟨((signedLoopPullbacksReindex k₀ E o.symm).trans signedMatrix).trans
      ((MulEquiv.opOp _).trans G.signedEquiv)⟩,
    ⟨((unsignedReindex E o.symm).trans unsignedMatrix).trans
      ((MulEquiv.opOp _).trans G.unsignedEquiv)⟩⟩

end NumberedContraction

private theorem transport_boundary_numbering {r : ℕ} [NeZero r] {I : Type}
    [Fintype I] [DecidableEq I] (u : ZMod r → ℤ × ℤ) (ρ : I → ZMod r)
    (hu : IsSmoothCompleteFan u) (c : List (ZMod r)) (hc : IsContraction u ρ c)
    (n : ℕ) (hn : n = (remaining c).length) (A : ZMod n → pic u ρ hu c)
    (ha : ∀ k, (A k).val = (relations u I).mkQ
      (finalBoundary u ρ c ((remaining c).getD k.val 0))) :
    let E := SkewExchangeMatrix.ofChargeCoordinates (coords u ∘ ρ)
    (signedLoopPullbacks k₀ E ≃* QPainleve.signedBoundaryIsometryGroup (picForm u ρ hu c) A) →
    (unsignedLoopPullbacks k₀ E ≃* QPainleve.boundaryRotationGroup (picForm u ρ hu c) A) →
    Nonempty (SignedClusterModularGroup (exchangeMatrix u ρ) ≃*
      signedBoundaryIsometryGroup (picForm u ρ hu c) (boundary u ρ hu hc)) ∧
    Nonempty (UnsignedClusterModularGroup (exchangeMatrix u ρ) ≃*
      boundaryRotationGroup (picForm u ρ hu c) (boundary u ρ hu hc)) := by
  subst n
  have hA : A = boundary u ρ hu hc := funext fun k ↦ Subtype.ext (ha k)
  subst A
  intro E eSigned eUnsigned
  have hSeed : E.val = exchangeMatrix u ρ := seedMatrix_eq u ρ
  have hSigned : SignedClusterModularGroup E.val = SignedClusterModularGroup (exchangeMatrix u ρ) :=
    congrArg SignedClusterModularGroup hSeed
  have hUnsigned :
      UnsignedClusterModularGroup E.val = UnsignedClusterModularGroup (exchangeMatrix u ρ) :=
    congrArg UnsignedClusterModularGroup hSeed
  let β := picForm u ρ hu c
  let D := boundary u ρ hu hc
  have hIso : QPainleve.signedBoundaryIsometryGroup β D = signedBoundaryIsometryGroup β D := by
    ext e
    rw [QPainleve.mem_signedBoundaryIsometryGroup_iff]
    rfl
  have hRot : QPainleve.boundaryRotationGroup β D = boundaryRotationGroup β D := by
    change (QPainleve.signedBoundaryIsometryGroup β D).comap (MonoidHom.inl _ _) =
      (signedBoundaryIsometryGroup β D).comap (MonoidHom.inl _ _)
    rw [hIso]
  exact ⟨⟨(MulEquiv.submonoidCongr hSigned.symm).trans
      ((signedQsfEquiv k₀ E).symm.trans (eSigned.trans (MulEquiv.subgroupCongr hIso)))⟩,
    ⟨(MulEquiv.submonoidCongr hUnsigned.symm).trans
      ((unsignedQsfEquiv k₀ E).symm.trans (eUnsigned.trans (MulEquiv.subgroupCongr hRot)))⟩⟩

/-- Both comparisons use the same toric model and the same boundary numbering. -/
private theorem cluster_comparisons {r : ℕ} [NeZero r] (u : ZMod r → ℤ × ℤ)
    (hu : IsSmoothCompleteFan u) {I : Type} [Fintype I] [DecidableEq I]
    (ρ : I → ZMod r) (c : List (ZMod r)) (hc : IsContraction u ρ c)
    (hY : IsTargetPair u ρ c) :
    Nonempty (SignedClusterModularGroup (exchangeMatrix u ρ) ≃*
      signedBoundaryIsometryGroup (picForm u ρ hu c) (boundary u ρ hu hc)) ∧
    Nonempty (UnsignedClusterModularGroup (exchangeMatrix u ρ) ≃*
      boundaryRotationGroup (picForm u ρ hu c) (boundary u ρ hu hc)) := by
  let n := (survivingRayIndices c).card
  have hcard : n = r - c.length := by
    dsimp only [n]
    rw [card_survivingRayIndices, List.toFinset_card_of_nodup hc.nodup]
  let : NeZero n := ⟨hcard.symm ▸ Nat.sub_ne_zero_of_lt hc.length_lt⟩
  let f := (survivingRayIndices c).orderEmbOfFin (rfl : (survivingRayIndices c).card = n)
  let j := numberedRay f
  have hr : r = n + c.length := by rw [hcard, Nat.sub_add_cancel hc.length_lt.le]
  have hf (k : Fin r) : k ∈ Set.range f ↔ ZMod.finEquiv r k ∉ c := by
    simpa only [f, Finset.range_orderEmbOfFin, Finset.mem_coe] using mem_survivingRayIndices c k
  have hmem (k : ZMod n) : j k ∈ remaining c := by
    rw [remaining_eq_survivingRayIndices]
    exact List.mem_map_of_mem (((survivingRayIndices c).mem_sort (· ≤ ·)).mpr
      (Finset.orderEmbOfFin_mem _ _ _))
  have hstep := contract_eq_projections u c (blowupBoundary ρ)
  have hpull : ∀ k, (form₀ u I).projectOffNegOnes (c.map (blowupBoundary ρ)) (blowupBoundary ρ k) =
      finalBoundary u ρ c k := fun k ↦ congr($hstep.1 k).symm
  have hclasses : contractedClasses u ρ c = (form₀ u I).orthogonalizeNegOnes
      (c.map (blowupBoundary ρ)) := congrArg Prod.snd hstep
  have hs : ∀ y ∈ (form₀ u I).orthogonalizeNegOnes (c.map (blowupBoundary ρ)),
      form₀ u I y y = -1 := by
    rw [← hclasses]
    exact hc.sq
  have hsum : ∑ k, finalBoundary u ρ c (j k) = delta u ρ c := target_numerics u ρ c
  obtain ⟨A, hA, ⟨eSigned⟩, ⟨eUnsigned⟩⟩ := compare_numbered_contraction u ρ c hr rfl f hf hu hc hs
    hpull (by rw [hsum]; exact hY.primitive)
    (by
      intro k
      change 0 ≤ form₀ u I (∑ i, finalBoundary u ρ c (j i)) (finalBoundary u ρ c (j k))
      rw [hsum]
      exact hY.nef (j k) (hmem k))
    (by rw [hsum]; exact hY.sq_delta)
  have hn : n = (remaining c).length := by
    rw [remaining_eq_survivingRayIndices, List.length_map, Finset.length_sort]
  have hget (k : ZMod n) : (remaining c).getD k.val 0 = j k := by
    have hval {m : ℕ} [NeZero m] (x : ZMod m) : ((ZMod.finEquiv m).symm x).val = x.val := by
      cases m with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ m => rfl
    have h := getD_remaining_eq c ((ZMod.finEquiv n).symm k)
    rw [hval] at h
    exact h
  exact transport_boundary_numbering u ρ hu c hc n hn A
    (fun k ↦ by rw [hget]; exact hA k) eSigned eUnsigned

/-- The signed substitutions identify with the signed boundary isometries. -/
theorem nonempty_mulEquiv_signedBoundaryIsometryGroup
    {r : ℕ} [NeZero r] (u : ZMod r → ℤ × ℤ) (hu : IsSmoothCompleteFan u)
    {I : Type} [Fintype I] [DecidableEq I] (ρ : I → ZMod r) (c : List (ZMod r))
    (hc : IsContraction u ρ c) (hY : IsTargetPair u ρ c) :
    Nonempty (SignedClusterModularGroup (exchangeMatrix u ρ) ≃*
      signedBoundaryIsometryGroup (picForm u ρ hu c) (boundary u ρ hu hc)) :=
  (cluster_comparisons u hu ρ c hc hY).1

/-- Inversion-free substitutions identify with the boundary rotations. -/
theorem nonempty_mulEquiv_boundaryRotationGroup
    {r : ℕ} [NeZero r] (u : ZMod r → ℤ × ℤ) (hu : IsSmoothCompleteFan u)
    {I : Type} [Fintype I] [DecidableEq I] (ρ : I → ZMod r) (c : List (ZMod r))
    (hc : IsContraction u ρ c) (hY : IsTargetPair u ρ c) :
    Nonempty (UnsignedClusterModularGroup (exchangeMatrix u ρ) ≃*
      boundaryRotationGroup (picForm u ρ hu c) (boundary u ρ hu hc)) :=
  (cluster_comparisons u hu ρ c hc hY).2

/-! ## The challenge for the two presentations -/

/-- The challenge for the four-vertex seed. -/
theorem FourVertex.nonempty_mulEquiv :
    Nonempty (SignedClusterModularGroup (exchangeMatrix FourVertex.rays FourVertex.center) ≃*
      signedBoundaryIsometryGroup (picForm FourVertex.rays FourVertex.center
        FourVertex.isSmoothCompleteFan [])
        (boundary FourVertex.rays FourVertex.center FourVertex.isSmoothCompleteFan
          FourVertex.isContraction)) :=
  nonempty_mulEquiv_signedBoundaryIsometryGroup _ _ _ _ _ FourVertex.isTargetPair

/-- The challenge for the one-component example. -/
theorem OneComponent.nonempty_mulEquiv :
    Nonempty (SignedClusterModularGroup (exchangeMatrix OneComponent.rays OneComponent.center) ≃*
      signedBoundaryIsometryGroup (picForm OneComponent.rays OneComponent.center
        OneComponent.isSmoothCompleteFan OneComponent.contraction)
        (boundary OneComponent.rays OneComponent.center OneComponent.isSmoothCompleteFan
          OneComponent.isContraction)) :=
  nonempty_mulEquiv_signedBoundaryIsometryGroup _ _ _ _ _ OneComponent.isTargetPair

end QPainleveChallenge.Toric

end
