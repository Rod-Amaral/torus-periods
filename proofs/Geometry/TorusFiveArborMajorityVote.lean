import TorusFiveArborMajorityRows
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Samples
open Torus.Compression.Pivot.Rows
variable {x y:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {σ₀:Fin (p^a)→Fin (p^k)}

/-- The selected height is the repeated residue if there is one. -/
def vote (a D:ℕ) (z:ℕ→ℤ) (x:ℕ):ℤ:=
  if z (x+3^a)≡z (x+3^a*2) [ZMOD (3:ℤ)^(a+D)] then z (x+3^a) else z x

def Pair (a D:ℕ) (z:ℕ→ℤ) (x:ℕ):Prop:=
  z x≡z (x+3^a) [ZMOD (3:ℤ)^(a+D)] ∨
  z x≡z (x+3^a*2) [ZMOD (3:ℤ)^(a+D)] ∨
  z (x+3^a)≡z (x+3^a*2) [ZMOD (3:ℤ)^(a+D)]

theorem vote_support {i:ℕ} (H:Pair a D z i):
    2≤(values 3 a 1 D z i (vote a D z i)).card:=by
  let S:=values 3 a 1 D z i (vote a D z i)
  have K {x y:Fin (3^1)} (N:x≠y) (I:x∈S) (J:y∈S):2≤S.card:=by
    by_contra! L
    exact N (card_le_one.mp (by omega:S.card≤1) _ I _ J)
  have M (x:Fin (3^1)) (h:z (i+3^a*x.val)≡vote a D z i [ZMOD (3:ℤ)^(a+D)]):x∈S:=
    mem_filter.mpr ⟨mem_univ _,by rwa [Nat.add_sub_cancel]⟩
  by_cases L:z (i+3^a)≡z (i+3^a*2) [ZMOD (3:ℤ)^(a+D)]
  · apply K (x:=1) (y:=2) (by decide)
    · apply M
      simpa only [vote,ite_eq_left L,show (1:Fin (3^1)).val=1 by rfl,mul_one] using
        Int.ModEq.refl (n:=(3:ℤ)^(a+D)) (z (i+3^a))
    apply M
    simpa only [vote,ite_eq_left L,show (2:Fin (3^1)).val=2 by rfl] using L.symm
  have P:(0:Fin (3^1))∈S:=by
    apply M
    simp [vote,L]
  rcases H with B|B|B
  · apply K (y:=1) (by decide: (0:Fin (3^1))≠1) P
    apply M
    simpa only [vote,ite_eq_right L,show (1:Fin (3^1)).val=1 by rfl,mul_one] using B.symm
  · apply K (y:=2) (by decide: (0:Fin (3^1))≠2) P
    apply M
    simpa only [vote,ite_eq_right L,show (2:Fin (3^1)).val=2 by rfl] using B.symm
  exact False.elim (L B)

theorem vote_chosen (D:ℕ) (z:ℕ→ℤ) (i:ℕ) (I:i<3^a):
    ∃u<3^(a+1),i≡u [MOD 3^a] ∧ vote a D z i=z u:=by
  rw [vote,pow_succ]
  split
  · exact ⟨i+3^a,by omega,by simp [Nat.ModEq],rfl⟩
  exact ⟨i,by omega,Nat.ModEq.refl _,rfl⟩

theorem vote_block (H:Feasible 3 (a+1) n z) (K:∀i<3^a,Pair a (d+1) z i)
    (S:Short 3 a (d+1) (vote a (d+1) z)):
    Block 3 a (a+(d+1)):=by
  have E:Enough 3 a 1 (d+1) z (vote a (d+1) z):=by
    intro i I j J _
    exact lt_of_lt_of_le (by decide:3^1<2+2)
      (Nat.add_le_add (vote_support (K i I)) (vote_support (K j J)))
  obtain ⟨w,W,T⟩:=select H S (vote_chosen _ _) E
  exact ⟨d,by omega,w,W,T⟩

#print axioms vote_block

end Samples

end Majority

end Pivot

end Torus.Compression
