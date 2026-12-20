import TorusBase

/-!
# Distinct points on the finite torus

An indexed cap can have coincident residues only when it has at most two
indices. In that case two available rows suffice to realize its cardinality.
-/

namespace Torus

/-- Take the standard integer representatives of a point on the grid. -/
def reprPoint {m n : ℕ} (a : Fin m × Fin n) : Point := (a.1.val, a.2.val)

/-- A set of k distinct grid points with no collinear triple of distinct points. -/
def HasSet (m n k : ℕ) : Prop :=
  ∃ S : Finset (Fin m × Fin n), S.card = k ∧
    ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, A ≠ B → A ≠ C → B ≠ C →
      ¬Line m n (reprPoint A) (reprPoint B) (reprPoint C)

private theorem hasSet_of_injective {m n k : ℕ} {g : Fin k → Fin m × Fin n}
    (hg : Function.Injective g) (hc : Cap m n (reprPoint ∘ g)) : HasSet m n k := by
  refine ⟨Finset.univ.image g, by simp [Finset.card_image_of_injective _ hg], ?_⟩
  intro A hA B hB C hC
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hC
  intro hij hil hjl
  exact hc i j l (mt (congrArg g) hij) (mt (congrArg g) hil) (mt (congrArg g) hjl)

private theorem injective_of_cap {m n k : ℕ} {g : Fin k → Fin m × Fin n}
    (hk : 2 < k) (hc : Cap m n (reprPoint ∘ g)) : Function.Injective g := by
  intro i j he
  by_contra hij
  have hlt : ({i,j} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
    simpa [hij] using hk
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  apply hc i j l hij (Ne.symm hl.1) (Ne.symm hl.2)
  simp only [Function.comp_apply, he]
  refine ⟨0, 1, (reprPoint (g l)).1 - (reprPoint (g j)).1,
    (reprPoint (g l)).2 - (reprPoint (g j)).2, ?_, ?_, ?_, ?_⟩ <;> simp

private def residue {d : ℕ} (hd : 0 < d) (x : ℤ) : Fin d :=
  ⟨(x % d).toNat, by
    have := Int.emod_lt_of_pos x (show (0:ℤ) < d by omega)
    omega⟩

private theorem residue_eq {d : ℕ} (hd : 0 < d) (x : ℤ) :
    x ≡ (residue hd x).val [ZMOD d] := by
  simp only [residue, Int.ModEq, Int.toNat_of_nonneg
    (Int.emod_nonneg x (show (d:ℤ) ≠ 0 by omega)), Int.emod_emod]

theorem hasSet_iff {m n k : ℕ} (hm : 1 < m) (hn : 0 < n) :
    HasSet m n k ↔ HasCap m n k := by
  constructor
  · rintro ⟨S, hS, h⟩
    let e := (Finset.equivFinOfCardEq hS).symm
    refine ⟨fun i => reprPoint (e i).val, ?_⟩
    intro i j l hij hil hjl
    exact h _ (e i).property _ (e j).property _ (e l).property
      (fun he => hij (e.injective (Subtype.ext he)))
      (fun he => hil (e.injective (Subtype.ext he)))
      (fun he => hjl (e.injective (Subtype.ext he)))
  · rintro ⟨f, hf⟩
    by_cases hk : k ≤ 2
    · let g : Fin k → Fin m × Fin n := fun i => (⟨i.val, by omega⟩, ⟨0, hn⟩)
      have inj : Function.Injective g := fun _ _ he =>
        Fin.ext (congrArg (fun z : Fin m × Fin n => z.1.val) he)
      apply hasSet_of_injective inj
      intro i j l hij hil hjl
      omega
    · have hpos : 0 < m := by omega
      let g : Fin k → Fin m × Fin n := fun i =>
        (residue hpos (f i).1, residue hn (f i).2)
      have hc : Cap m n (reprPoint ∘ g) := by
        intro i j l hij hil hjl
        rintro ⟨a, b, u, v, h₁, h₂, h₃, h₄⟩
        apply hf i j l hij hil hjl
        exact ⟨a, b, u, v,
          ((residue_eq hpos (f j).1).sub (residue_eq hpos (f i).1)).trans h₁,
          ((residue_eq hn (f j).2).sub (residue_eq hn (f i).2)).trans h₂,
          ((residue_eq hpos (f l).1).sub (residue_eq hpos (f i).1)).trans h₃,
          ((residue_eq hn (f l).2).sub (residue_eq hn (f i).2)).trans h₄⟩
      exact hasSet_of_injective (injective_of_cap (lt_of_not_ge hk) hc) hc

theorem tau_isGreatest {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    IsGreatest {k | HasSet m n k} (tau m n) := by
  have hm' : 0 < m := by omega
  exact ⟨(hasSet_iff hm hn).mpr (tau_spec hm' hn),
    fun _ h => le_tau hm' ((hasSet_iff hm hn).mp h)⟩

end Torus
