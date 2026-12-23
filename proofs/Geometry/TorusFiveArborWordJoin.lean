import TorusFiveArborWordInitial
namespace Torus.Compression.Sums
open Finset
open scoped Classical Pointwise
variable {p a b c k t q h r m n d:ℕ} [Fact p.Prime]
variable {A B C:Finset (Word p k)} {x y z v:Word p k} {i j:Fin k} {α β γ:ZMod p}

variable {f g l:ZMod p→ℕ}

def join (k:ℕ) (f:ZMod p→ℕ):Finset (Word p (k+1)):=
  univ.biUnion fun i:ZMod p=>(start p k (f i)).image (append i)

theorem mem_join {u:Word p (k+1)}:
    u∈join k f ↔ ∃α:ZMod p,∃x∈start p k (f α),append α x=u:=by
  simp [join]

theorem count_join (H:∀i,f i≤p^k):(join k f).card=∑i,f i:=by
  have K (a b:ZMod p) (x y:Word p k) (E:append a x=append b y):a=b∧x=y:=by
    exact ⟨by simpa [append] using congrFun E 0,funext fun j=>by
      simpa [append] using congrFun E j.succ⟩
  have U:Set.PairwiseDisjoint (↑(univ:Finset (ZMod p)):Set (ZMod p))
      (fun i=>(start p k (f i)).image (append i)):=by
    intro i _ j _ ij
    apply disjoint_left.mpr
    intro z X Y
    obtain ⟨x,_,rfl⟩:=mem_image.mp X
    obtain ⟨y,_,E⟩:=mem_image.mp Y
    exact ij (K _ _ _ _ E).1.symm
  rw [join,card_biUnion U]
  exact sum_congr rfl fun i _=>by
    rw [card_image_of_injective _ (fun x y H=> (K i i x y H).2),size (H i)]

def Fit (p k a b c:ℕ) [Fact p.Prime]:Prop:=
  Avoid (start p k a) (start p k b) (start p k c)

theorem empty (Q:¬(0<a∧0<b∧0<c)):Fit p k a b c:=by
  intro x X y Y z Z _
  have:=mem_start.mp X
  have:=mem_start.mp Y
  have:=mem_start.mp Z
  omega

theorem merge (A:∀i,f i≤p^k) (B:∀i,g i≤p^k) (C:∀i,l i≤p^k)
    (J:∀i j t,i+j+t=0 → Fit p k (f i) (g j) (l t)):
    Fit p (k+1) (∑i,f i) (∑j,g j) (∑t,l t):=by
  let L:ZMod p→ℕ:=fun v=>l (v+1)
  have U:(join k L).card=∑t,l t:=by
    rw [count_join (fun i=>C (i+1))]
    exact Equiv.sum_comp (Equiv.addRight (1:ZMod p)) l
  have P:Avoid (join k f) (join k g) (join k L):=by
    intro x X y Y z Z E
    obtain ⟨i,u,U₁,rfl⟩:=mem_join.mp X
    obtain ⟨j,v,V₁,rfl⟩:=mem_join.mp Y
    obtain ⟨t,w,W₁,rfl⟩:=mem_join.mp Z
    have Q:i+j+t= -1:=by simpa [append,last] using congrFun E 0
    apply J i j (t+1) (by linear_combination Q) u U₁ v V₁ w W₁
    funext a
    simpa [append,last] using congrFun E a.succ
  have V:=P.initial
  rw [count_join A,count_join B,U] at V
  exact V

#print axioms merge

end Torus.Compression.Sums
