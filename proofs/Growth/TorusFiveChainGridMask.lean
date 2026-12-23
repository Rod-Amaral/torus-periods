import TorusFiveChainGridLift
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

def ix (x y:ℕ) := x+32*y

def at64 (p:Point) := ix (p.1%16).toNat (p.2%64).toNat

theorem coords (p:Point) : ∃x y:ℕ,x<16 ∧ y<64 ∧ at64 p=ix x y ∧
    p.1%16=x ∧ p.2%64=y :=
  ⟨_,_,by omega,by omega,
    rfl,by omega,by omega⟩

def paint (xs:List ℕ) (f:ℕ→ℕ) : ℕ := xs.foldr (fun t m=>f t ||| m) 0

theorem paint_hit {xs:List ℕ} {f:ℕ→ℕ} {k:ℕ} (e:(paint xs f).testBit k=true) :
    ∃t ∈ xs,(f t).testBit k=true:=by
  induction xs with
  | nil => simp [paint] at e
  | cons a xs ih =>
    change (f a ||| paint xs f).testBit k=true at e
    rw [Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    obtain ⟨t,ht,g⟩:=ih h
    exact ⟨t,List.mem_cons_of_mem _ ht,g⟩

def sx (t:ℕ) := if t<16 then t else if t<24 then 2*(t-16)+1 else 1
def sy (t:ℕ) := if t<16 then 1 else if t<24 then 2 else 4*(t-24)

def stripe (t:ℕ) : ℕ :=
  paint (List.range 64) fun u=>2^(ix ((u*sx t)%16) ((u*sy t)%64))

def tile (m:ℕ) : ℕ := (m ||| (m <<< 16)) ||| ((m ||| (m <<< 16)) <<< 2048)

def gap (i j:ℕ) : ℕ := 2064-i+j

theorem stripe_hit {k t:ℕ} (h:(tile (stripe t)).testBit k=true) :
    ∃a b u:ℕ,a<2 ∧ b<2 ∧ k=ix ((u*sx t)%16) ((u*sy t)%64)+16*a+2048*b:=by
  unfold tile at h
  have E {j:ℕ} (q:((stripe t ||| (stripe t <<< 16))).testBit j=true) :
      ∃a u:ℕ,a<2 ∧ j=ix ((u*sx t)%16) ((u*sy t)%64)+16*a:=by
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq] at q
    rcases q with e|⟨l,e⟩
    · obtain ⟨u,_,g⟩:=paint_hit e
      simp only [Nat.testBit_two_pow,decide_eq_true_eq] at g
      exact ⟨0,u,by decide,by omega⟩
    obtain ⟨u,_,g⟩:=paint_hit e
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at g
    exact ⟨1,u,by decide,by omega⟩
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with e|⟨l,e⟩
  · obtain ⟨a,u,ha,g⟩:=E e
    exact ⟨a,0,u,ha,by decide,by omega⟩
  obtain ⟨a,u,ha,g⟩:=E e
  exact ⟨a,1,u,ha,by decide,by omega⟩

theorem stripe_diff {p q:Point} {t:ℕ}
    (h:(tile (stripe t)).testBit (gap (at64 p) (at64 q))=true) :
    ∃u:ℤ, q.1-p.1 ≡ u*sx t [ZMOD (16:ℕ)] ∧ q.2-p.2 ≡ u*sy t [ZMOD (64:ℕ)] := by
  obtain ⟨x,y,hx,hy,e,ax,ay⟩:=coords p
  obtain ⟨z,w,hz,hw,g,az,aw⟩:=coords q
  obtain ⟨a,b,u,ha,hb,hit⟩:=stripe_hit h
  rw [e,g] at hit
  unfold gap ix at hit
  have fx : 16+z-x=(u*sx t)%16+16*a:=by omega
  have fy : 64+w-y=(u*sy t)%64+64*b:=by omega
  refine ⟨u,?_,?_⟩ <;> unfold Int.ModEq <;> norm_cast <;> omega

#print axioms stripe_diff

end Torus.Chain
