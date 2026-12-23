import TorusFiveStripRange
namespace Torus.Strips
variable {q p : ℕ}

theorem close_least (hq : q.Prime) (hp : p.Prime) (near : p<2*q)
    (bounds : (54≤q ∧ q+6≤p) ∨ q+17≤p) :
    IsLeast {M | SetPeriod (q*p) M} ((q*p)^3) ∧
    ∀ M, SetPeriod (q*p) M → (q*p)^3 ∣ M := by
  rw [←close_primes hq hp near bounds]
  exact all_widths _ (hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos))

theorem width589 : IsLeast {M | SetPeriod 589 M} 204336469 ∧
    ∀ M, SetPeriod 589 M → 204336469 ∣ M := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  have g : Gap 19 31 := by unfold Gap;decide
  have exact' := all_widths (19*31) (by decide)
  rw [formula (by decide) (by decide) (by decide) g (by decide)] at exact'
  exact exact'

theorem width943 : IsLeast {M | SetPeriod 943 M} 838561807 ∧
    ∀ M, SetPeriod 943 M → 838561807 ∣ M :=
  close_least (q:=23) (p:=41) (by decide) (by decide) (by decide) (by decide)

theorem width4087 : IsLeast {M | SetPeriod 4087 M} 68267486503 ∧
    ∀ M, SetPeriod 4087 M → 68267486503 ∣ M :=
  close_least (q:=61) (p:=67) (by decide) (by decide) (by decide) (by decide)

#print axioms close_least
#print axioms width589
#print axioms width943
#print axioms width4087
end Torus.Strips
