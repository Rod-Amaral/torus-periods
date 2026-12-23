import TorusFiveEightRectFan

/-! Even and odd slope classes force incompatible equalities. -/
namespace Torus.Rectangle8
variable {w : H → H}

theorem Fan.first_rule (F : Fan 1 w) :
    4*w 0 ≠ 4*w 4 ∧ 4*w 2 ≠ 4*w 6 ∧ (4*w 1=4*w 5 ∨ 4*w 3=4*w 7) := by
  obtain ⟨a,b,c⟩ := first _ _ _ _ F.test ⟨_,F.best 1 (by decide)⟩
  refine ⟨a,b,?_⟩
  rcases c with ⟨h,c⟩|⟨h,c⟩
  · exact Or.inl ((c _ (.inl (F.best 1 (by decide)))).trans (c _ (.inr (F.best 5 (by decide)))).symm)
  exact Or.inr ((c _ (.inl (F.best 3 (by decide)))).trans (c _ (.inr (F.best 7 (by decide)))).symm)

theorem Fan.no_one (F : Fan 1 w) : False := by
  have g : 4*w 1 ≠ 4*w 5 ∧ 4*w 3 ≠ 4*w 7 :=
    ⟨F.rotate.first_rule.1,F.rotate.first_rule.2.1⟩
  exact F.first_rule.2.2.elim g.1 g.2

theorem Fan.second_rule (F : Fan 2 w) :
    fixed (w 1) (w 3) (w 5) (w 7) ∧
    (fixed (w 0) (w 2) (w 4) (w 6) → 2*w 0≠2*w 4 ∧ 2*w 1=2*w 5) := by
  obtain ⟨⟨h,c⟩,d⟩ := second _ _ _ _ F.test ⟨_,F.best 1 (by decide)⟩
  constructor
  · have a := c _ (.inl (F.best 1 (by decide)))
    exact ⟨a.trans (c _ (.inr (.inl (F.best 3 (by decide))))).symm,
      a.trans (c _ (.inr (.inr (.inl (F.best 5 (by decide)))))).symm,
      a.trans (c _ (.inr (.inr (.inr (F.best 7 (by decide)))))).symm⟩
  intro u
  obtain ⟨a,_,b,f⟩ := d u
  exact ⟨a,(f _ (.inl (F.best 1 (by decide)))).trans (f _ (.inr (F.best 5 (by decide)))).symm⟩

theorem Fan.no_two (F : Fan 2 w) : False := by
  have z : fixed (w 2) (w 4) (w 6) (w 0) := F.rotate.second_rule.1
  have h : fixed (w 0) (w 2) (w 4) (w 6) :=
    ⟨z.2.2.symm,z.2.2.symm.trans z.1,z.2.2.symm.trans z.2.1⟩
  have ne : 2*w 1 ≠ 2*w 5 := (F.rotate.second_rule.2 F.second_rule.1).1
  exact ne (F.second_rule.2 h).2

#print axioms Fan.no_one
#print axioms Fan.no_two
end Torus.Rectangle8
