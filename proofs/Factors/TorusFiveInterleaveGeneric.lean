import TorusFiveInterleaveTail
namespace Torus.Interleave
open Digits
variable {a p k t x y z r s n e g v w : ℕ} {f:ℕ → ℤ}
variable {i j l:Group a p}

def block (t:ℕ) (f:ℕ→ℤ) (i:Group a p) : Point := word p (t+1) (letter i) i.2.2.val f

theorem composite_clear (tail:Tail p n f) (ha:0<a) (large:p≤2^t) (ij:i≠j) (il:i≠l) (jl:j≠l)
    (B:Line (2^a) (2^(2*a-1)) (binary t i) (binary t j) (binary t l))
    (P:Line p (p^(t+1)*n) (block t f i) (block t f j) (block t f l)) : False := by
  obtain ⟨d,e,m,q,x,y,z,w⟩ := B
  simp only [Int.natCast_pow,Nat.cast_ofNat] at x y z w
  have H : Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (binary t i) (binary t j) (binary t l) :=
    ⟨d*m,d*q,e*m,e*q,x.symm,y.symm,z.symm,w.symm,by ring⟩
  have W : lineWord p n (t+1) (letter i) (letter j) (letter l) i.2.2.val j.2.2.val l.2.2.val f := by
    obtain ⟨d,e,m,q,x,y,z,w⟩ := P
    simp only [Nat.cast_mul,Int.natCast_pow] at y w
    exact ⟨d*m,d*q,e*m,e*q,x.symm,y.symm,z.symm,w.symm,by ring⟩
  obtain ⟨_,u,v,w,h⟩ := suffix i.2.2.isLt j.2.2.isLt l.2.2.isLt
    (guard ha large ij il jl H) (guard ha large jl ij.symm il.symm H.rotate)
    (guard ha large il.symm jl.symm ij H.rotate.rotate) W
  exact tail _ _ _ i.2.2.isLt j.2.2.isLt l.2.2.isLt u v w h

theorem combine (co:Nat.Coprime 2 p) (cop:Nat.Coprime 2 n) (tail:Tail p n f)
    (ha:0<a) (large:p≤2^t) :
    HasCap (2^a*p) (2^(2*a-1)*(p^(t+1)*n)) (2*(2^a*p)) := by
  have base := co.mul_right ((co.pow_right (t+1)).mul_right cop)
  have both : Nat.Coprime (2^a*2^(2*a-1)) (p*(p^(t+1)*n)) :=
    (base.pow_left _).mul_left (base.pow_left _)
  let e := (Fintype.equivFinOfCardEq (α:=Group a p) (n:=2*(2^a*p)) (by simp [Group])).symm
  have take (i:Fin (2*(2^a*p))) := glue both (binary t (e i)) (block t f (e i))
  choose g H using take
  refine ⟨g,?_⟩
  intro i j k ij ik jk L
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H i
  obtain ⟨b₁,b₂,b₃,b₄⟩ := H j
  obtain ⟨c₁,c₂,c₃,c₄⟩ := H k
  obtain ⟨A,B⟩ := (split both _ _ _).mp L
  exact composite_clear tail ha large (e.injective.ne ij) (e.injective.ne ik) (e.injective.ne jk)
    (line_congr a₁ a₂ b₁ b₂ c₁ c₂ A) (line_congr a₃ a₄ b₃ b₄ c₃ c₄ B)

theorem any_odd (pos:0<p) (co:Nat.Coprime 2 p) (ha:0<a) :
    tau (2^a*p) (2^(2*a-1)*p^(2*Nat.clog 2 p+1)) = 2*(2^a*p) := by
  have high := Nat.le_pow_clog (by decide : 1<2) p
  have cert := combine co (co.pow_right _) (binary_tail high) ha high
  rw [←pow_add,show Nat.clog 2 p+1+Nat.clog 2 p=2*Nat.clog 2 p+1 by omega] at cert
  exact le_antisymm (tau_bound _ _) (le_tau (Nat.mul_pos (by positivity) pos) cert)

#print axioms combine
#print axioms any_odd
end Torus.Interleave
