import TorusFiveArborRatioSelect
namespace Torus.Near
open Finset ArcGap Tall Ovals
open scoped Classical
variable {m n p q a b k t u v d N r s : ℕ} {I J : Type}

def Rainbow (m n:ℕ) (f:I→Point) (w:I→J) :=
  ∀i j k:I,i≠j → i≠k → j≠k → Line m n (f i) (f j) (f k) →
    w i≠w j ∧ w i≠w k ∧ w j≠w k

def Paint (m n t N:ℕ) := ∃f:Fin N→Point, ∃w:Fin N→Fin t,Rainbow m n f w

theorem Multi.color [NeZero m] [Fact p.Prime] {f:Fin N→Point} (h:Multi m n p d f)
    (hn:0<n) (wide:Space m p d) (large:7≤p) (few:d<2*m) :
    Paint m n (p+1) N := by
  obtain ⟨S,A,B⟩:=h.enclose hn large few wide
  have E (i:Fin N):projection p f i∈S:=
    B (base m f i) (mem_image.mpr ⟨i,mem_part.mpr ⟨mem_univ _,rfl⟩,rfl⟩)
  let g (i:Fin N):↥S:=⟨projection p f i,E i⟩
  obtain ⟨e⟩:Nonempty (↥S ↪ Fin (p+1)):=by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe,Fintype.card_fin]
    exact A.hi
  refine ⟨f,fun i=>e (g i),?_⟩
  intro i j k ij ik jk L
  have bad : det (g i).val (g j).val (g k).val ≠ 0 := by
    intro he
    apply h.cap _ _ _ ij ik jk
    exact (Torus.split h.co _ _ _).mpr ⟨L,(plane_det (Tree.prime p) _ _ _).mpr he⟩
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> apply bad <;> rw [e.injective eq] <;> simp [det]
  ring

theorem color [NeZero m] (hp:p.Prime) (hn:0<n) (wide:Space m p d)
    (co:Nat.Coprime (m*n) (p*p)) (large:7≤p) (few:d<2*m) (enough:d+3≤p+1)
    (big:m*(p+1)≤tau (m*p) (n*p)+d) :
    Paint m n (p+1) (tau (m*p) (n*p)) := by
  let _ : Fact p.Prime:=⟨hp⟩
  obtain ⟨f,cap⟩ := tau_spec (Nat.mul_pos (NeZero.pos m) hp.pos) (Nat.mul_pos hn hp.pos)
  have h : Multi m n p d f := ⟨co,by omega,cap,by rw [Fintype.card_fin];exact big,enough⟩
  exact h.color hn wide large few
end Torus.Near
