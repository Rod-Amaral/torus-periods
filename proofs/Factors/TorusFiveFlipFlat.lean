import TorusFiveFlipValue
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k:ℕ} {z:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)
variable {u:ℕ}

theorem UniformAt.concentrated (h:Feasible 2 (a+1+t+1+1) n z)
    (b:Prefix 2 (a+1+t+1+1) (t+1) z)
    (full:Filled (a+1+t+1) t z) (cost:UniformAt (a+1+t+1) (t+1) u z)
    (pos:0<u) (lt:u<2^(a+1+t+1)) :
    ∃ S:Finset ℕ, S ⊆ range (2^(a+1+t+1+1)) ∧ 2^(a+1+t+1+1)≤S.card+2^(a+2) ∧
      ∀ x∈S, ∀ y∈S, (2:ℤ)^(t+2)∣z y-z x := by
  by_cases same:Prefix 2 (a+1+t+1+1) (t+2) z
  · exact ⟨_,Subset.rfl,by rw [card_range];exact Nat.le_add_right _ _,fun x hx y hy => same x (mem_range.mp hx) y (mem_range.mp hy)⟩
  obtain ⟨f,v⟩ := b.tint
  obtain ⟨_,A,sz⟩ := cost.value h b v (v.moves same) full pos lt
  obtain ⟨B,ba⟩ := exists_ne A
  refine ⟨(range (2^(a+1+t+1+1))).filter fun x => f x=B,filter_subset _ _,?_,?_⟩
  · have g := group_bit f ba (a+1+t+1+1)
    rw [sz] at g
    unfold groupSize at g
    omega
  intro x hx y hy
  obtain ⟨px,ex⟩ := mem_filter.mp hx
  obtain ⟨py,ey⟩ := mem_filter.mp hy
  exact (v.diff (mem_range.mp px) (mem_range.mp py)).mp (ex.trans ey.symm)

theorem OneClass.long_branch (c:OneClass (a+1) (t+1) (f ∘ put i) A)
    (h:Feasible 2 (a+1+t+1+1+1) n z) (b:Prefix 2 (a+1+t+1+1+1) (t+1) z)
    (v:Tint 2 (a+1+t+1+1+1) (t+1) z f)
    (full:Filled (a+1+t+1+1) (t+1) z) (li:l≠i)
    (off:∀ x<2^(a+1+t+1+1),f (put l x)≠A) :
    ∃ S:Finset ℕ, S ⊆ range (2^(a+1+t+1+1)) ∧ 2^(a+1+t+1+1)≤S.card+2^(a+2) ∧
      ∀ x∈S, ∀ y∈S, (2:ℤ)^(t+3)∣z (put l y)-z (put l x) := by
  have fix : Solid 2 (a+1+t+1+1) (f ∘ put l) (f (put l 0)) := fun x hx =>
    (by decide : ∀ a b c:ZMod 2, b≠a → c≠a → b=c) A _ _ (off _ hx) (off 0 (by positivity))
  have same : Prefix 2 (a+1+t+1+1) (t+1) (child z l) := by
    intro x hx y hy
    have q := (v.diff (put_lt l hx) (put_lt l hy)).mp ((fix x hx).trans (fix y hy).symm)
    rw [dy h.lip,pow_succ'] at q
    exact Int.dvd_of_mul_dvd_mul_left (by decide:(↑(2:ℕ):ℤ)≠0) q
  let u:=2^(a+1+t+1)-2^(a+1)
  have size : groupSize 2 (a+1+t+1+1) (f ∘ put i) A=2^(a+2) := by
    rw [show a+1+t+1+1=a+1+1+(t+1) by omega]
    exact c.size
  have cost : UniformAt (a+1+t+1) (t+1) u (child z l) := by
    intro x hx
    have g := full _ (put_lt l hx) _ le_rfl
    rw [load_step h.lip,v.cross_group li.symm hx (fix x hx) (Ne.symm (off 0 (by positivity))),
      size,show 2^(a+2)=2*2^(a+1) by exact pow_succ' _ _,show 2^(a+1+t+1+1)=2*2^(a+1+t+1) by exact pow_succ' _ _] at g
    unfold u
    change 2*2^(a+1)+2*load (a+1+t+1+1) (t+1) bit (child z l) x=2*2^(a+1+t+1) at g
    rw [←mul_add,add_comm (2^(a+1))] at g
    exact (Nat.sub_eq_of_eq_add (Nat.eq_of_mul_eq_mul_left (by decide:0<2) g).symm).symm
  have less : 2^(a+1)<2^(a+1+t+1) :=
    (Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mpr (by omega)
  have p : 0<2^(a+1) := by positivity
  obtain ⟨S,sub,high,e⟩ := cost.concentrated ((h.raise_height (Nat.le_succ n)).restrict l)
    same ((full.child b h.lip l).lower le_rfl) (by unfold u;omega) (by unfold u;omega)
  refine ⟨S,sub,high,fun x hx y hy => ?_⟩
  rw [dy h.lip,pow_succ']
  exact mul_dvd_mul_left _ (e x hx y hy)

#print axioms UniformAt.concentrated
#print axioms OneClass.long_branch
end Torus.Pencil
