import TorusFiveArborLevelMoreOne
namespace Torus.Pencil.Arbor
open Finset Torus.Tree Torus.Square
variable {p a d b x y k : ℕ} [Fact p.Prime] {z : ℕ → ℤ} {i r : ZMod p}

namespace Depth
variable {n t u h c e A B D:ℕ} {l j s U V W:ZMod p} {f:ℕ→ZMod p}
local notation "F" => ZMod p

variable {M₀ N₀:ℕ} {Z₀:ℕ→ℤ}

theorem rowCount (a:ℕ) (f:ℕ→F) (A:F) :
    groupSize p (a+1) f A=∑ i:F, groupSize p a (f ∘ put i) A := by
  unfold groupSize
  simp only [card_filter]
  rw [sum_digits];rfl

omit [Fact p.Prime] in
theorem solidTotal (g:Solid p a f U):groupSize p a f U=p^a:=by
  unfold groupSize
  rw [filter_true_of_mem (fun x hx=>g x (mem_range.mp hx)),card_range]

theorem firstTotal (P:First p a f) (Y:Present p (a+1) f U):p^a≤groupSize p (a+1) f U:=by
  obtain ⟨x,hx,L⟩:=Y
  obtain ⟨i,u,hu,rfl⟩:=breakdown hx
  have K:Solid p a (f ∘ put i) U:=fun y hy=>(P i y hy).trans ((P i u hu).symm.trans L)
  rw [rowCount]
  exact (solidTotal K).symm.le.trans (single_le_sum (f:=fun i=>groupSize p a (f ∘ put i) U) (fun _ _=>Nat.zero_le _) (mem_univ i))

theorem Stage.manySecond (E:Stage p M₀ N₀ Z₀ A h D s b (a+2) (n+2) z)
    (odd:2<p) (small:1+b<D) (v:Tint p (a+3) 1 z f) (M:Moves p (a+3) f)
    (Z:Solo (Needs p (a+2) 1 b z f) U) (Y:Majority p (a+3) f V):
    (p-1)*p^(a+2)+p^(a+1)≤groupSize p (a+3) f V:=by
  by_cases J:First p (a+2) f
  · obtain ⟨x,hx,y,hy,N⟩:=M
    have X:=Z _ (E.firstEvery small v ⟨x,hx,y,hy,N⟩ J hx)
    have Y':=Z _ (E.firstEvery small v ⟨x,hx,y,hy,N⟩ J hy)
    exact (N (X.trans Y'.symm)).elim
  rw [frozen_iff] at J
  push Not at J
  obtain ⟨i,m⟩:=J
  have K:DecidedBy p (a+2) 1 1 (child z i):=fun _ _ _ _ dx=>Lip.sub E.good.lip i dx
  have G:=v.down E.good.lip i
  have agree (x:ℕ) (hx:x<p^(a+2)) (ne:f (put i x)≠U):
      ¬Beyond p (a+2) f i (f (put i x)):=by
    intro W
    exact ne (Z _ (Needs.up E.good v
      ((E.down i).firstEvery (t:=0) (by omega) G m (G.first K) hx) W))
  have alt:∃x<p^(a+2),f (put i x)≠U:=by
    by_contra! h
    obtain ⟨x,hx,y,hy,L⟩:=m
    exact L ((h x hx).trans (h y hy).symm)
  obtain ⟨x,hx,nx⟩:=alt
  have W:=agree x hx nx
  have e:=(Beyond.blocked odd W).unique Y
  unfold Beyond at W
  push Not at W
  have X:Present p (a+2) (f ∘ put i) V:=⟨x,hx,e⟩
  have D:=(firstTotal (G.first K) X)
  rw [rowCount,←sum_erase_add _ _ (mem_univ i)]
  apply Nat.add_le_add _ D
  have C: (∑l∈(univ:Finset F).erase i, groupSize p (a+2) (f ∘ put l) V)=
      ∑ _l∈(univ:Finset F).erase i,p^(a+2):=by
    apply sum_congr rfl
    intro l hl
    exact solidTotal (fun y hy=>(W l (mem_erase.mp hl).1 y hy).trans e)
  rw [C,sum_const,card_erase_of_mem (mem_univ i),card_univ,ZMod.card,smul_eq_mul]

theorem majorityFromPair (three:p=3) (li:l≠i)
    (X:(p-1)*p^(a+2)+p^(a+1)≤groupSize p (a+3) (f ∘ put i) V)
    (Y:(p-1)*p^(a+2)+p^(a+1)≤groupSize p (a+3) (f ∘ put l) V):
    Majority p (a+4) f V:=by
  have H:groupSize p (a+3) (f ∘ put i) V+groupSize p (a+3) (f ∘ put l) V≤
      groupSize p (a+4) f V:=by
    rw [rowCount (a+3),←add_sum_erase _ _ (mem_univ i)]
    exact Nat.add_le_add_left (single_le_sum (f:=fun i=>groupSize p (a+3) (f ∘ put i) V) (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨li,mem_univ l⟩)) _
  subst p
  have S:=Nat.pow_pos (by decide:0<3) (n:=a+1)
  have T:3^(a+4)=27*3^(a+1):=by rw [show a+4=3+(a+1) by omega,pow_add];rfl
  have R:3^(a+2)=3*3^(a+1):=pow_succ' _ _
  unfold Majority
  rw [R] at X Y
  omega

#print axioms Stage.manySecond
#print axioms majorityFromPair

end Depth

end Torus.Pencil.Arbor
