import TorusFiveDuplexHit
namespace Torus.Duplex
open Ovals Extension
variable {p a b j : ℕ}

def lo (p:ℕ) := Nat.clog 2 (p+1)
def mid (p:ℕ) := Nat.clog 3 (p+1)
def Corner (p:ℕ) := Hit p (lo p) (mid p+1)
def baseHeight (p:ℕ) := 2^lo p*3^(mid p+1)

theorem west_bound (p:ℕ) : p+1≤2^lo p := Nat.le_pow_clog (by decide : 1<2) _
theorem east_bound (p:ℕ) : p+1≤3^mid p := Nat.le_pow_clog (by decide : 1<3) _

theorem corner (hp:p.Prime) (big:41≤p) (sum:3*(p+1)≤2^lo p+3^mid p) : Corner p :=
  hit hp big (west_bound p) (east_bound p) sum

theorem classify (hp:p.Prime) (big:41≤p) :
    Hit p a j ↔ lo p≤a ∧ mid p+1≤j ∧ (Corner p ∨ lo p<a ∨ mid p+1<j) := by
  constructor
  · intro h
    obtain ⟨x,y⟩ := h.necessary hp big
    refine ⟨x,y,?_⟩
    by_cases g : lo p=a
    · by_cases f : mid p+1=j
      · exact Or.inl (by unfold Corner; rwa [g,f])
      exact Or.inr (Or.inr (lt_of_le_of_ne y f))
    exact Or.inr (Or.inl (lt_of_le_of_ne x g))
  rintro ⟨x,y,t⟩
  cases j with
  | zero => omega
  | succ b =>
    by_cases eq : lo p=a ∧ mid p=b
    · obtain ⟨rfl,rfl⟩ := eq
      exact t.resolve_right (by omega)
    have u := (west_bound p).trans (Nat.pow_le_pow_right (by decide) x)
    have v := (east_bound p).trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le_succ y))
    apply hit hp big u v
    by_cases d : lo p<a
    · have h := Nat.pow_le_pow_right (by decide:0<2) (show lo p+1≤a by omega)
      rw [pow_succ] at h
      have := west_bound p
      omega
    have h := Nat.pow_le_pow_right (by decide:0<3) (show mid p+1≤b by omega)
    rw [pow_succ] at h
    have := east_bound p
    omega

theorem iff_sum (hp:p.Prime) (big:41≤p) (sum:3*(p+1)≤2^lo p+3^mid p) :
    Hit p a j ↔ lo p≤a ∧ mid p+1≤j := by
  rw [classify hp big,or_iff_left_of_imp (fun _ => corner hp big sum)]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,corner hp big sum⟩⟩

#print axioms classify
#print axioms iff_sum
end Torus.Duplex
