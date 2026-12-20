import TorusFiveLineTests

/-! All normalized 2,2,1 profiles have constant radius. The center is constant
    or quadratic with leading coefficient 2 or -2. -/
namespace Torus.Five.Profile
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def digit (k : ℕ) (i : K) : Row :=
  if i=0 then 0 else ⟨k/10^(i.val-1)%10,Nat.mod_lt _ (by decide)⟩

theorem coordinates (f : K → Row) (z : f 0 = 0) :
    digit (code (f 1) (f 2) (f 3) (f 4)) = f := by
  funext i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i;decide +kernel
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · simp [digit,z]
  · rw [digit,ite_eq_right (by decide)]
    apply Fin.ext
    dsimp only [code]
    rw [show (1:K).val = 1 by decide]
    norm_num
    omega
  · rw [digit,ite_eq_right (by decide)]
    apply Fin.ext
    dsimp only [code]
    rw [show (2:K).val = 2 by decide]
    norm_num
    omega
  · rw [digit,ite_eq_right (by decide)]
    apply Fin.ext
    dsimp only [code]
    rw [show (3:K).val = 3 by decide]
    norm_num
    omega
  · rw [digit,ite_eq_right (by decide)]
    apply Fin.ext
    dsimp only [code]
    rw [show (4:K).val = 4 by decide]
    norm_num
    omega

def Shape (f : K → Row) := ∃ a b : K,
  ((a=0 ∧ b=0) ∨ a=2 ∨ a= -2) ∧ ∀ i, radius (f i) = 1 ∧ center (f i) = a*i^2+b*i

theorem possible (k : ℕ) (hk : k ∈ accepted) : Shape (digit k) := by
  simp [accepted] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,0,by decide +kernel⟩
  · exact ⟨3,3,by decide +kernel⟩
  · exact ⟨2,2,by decide +kernel⟩
  · exact ⟨2,1,by decide +kernel⟩
  · exact ⟨3,2,by decide +kernel⟩
  · exact ⟨3,1,by decide +kernel⟩
  · exact ⟨2,0,by decide +kernel⟩
  · exact ⟨2,4,by decide +kernel⟩
  · exact ⟨3,0,by decide +kernel⟩
  · exact ⟨2,3,by decide +kernel⟩
  · exact ⟨3,4,by decide +kernel⟩

theorem shape {f : K → Row} (h : Fits f) (z : f 0 = 0) : Shape f := by
  have p := possible _ (list h z)
  rwa [coordinates _ z] at p

#print axioms shape
end Torus.Five.Profile
