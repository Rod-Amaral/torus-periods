import TorusFloor

/-! Charging short and long directions in a cap of any size. -/
namespace Torus.PrimeBudget
open Finset Shear
open scoped Classical
variable {p a h j k : ℕ} {f : Fin k → Point} {u : Fin k}

noncomputable def fee (p a h : ℕ) (A B v : Point) : ℕ :=
  if OnRay (p^a) (p^(a+h)) A B v then 1 else 0
noncomputable def costAt (p a h : ℕ) (A B : Point) : ℕ :=
  (∑ l ∈ range h, ∑ t ∈ units p a, fee p a h A B (t.val,(p:ℤ)^(l+1))) +
    ∑ t ∈ nonunits p a, fee p a h A B (1,(p:ℤ)^h*t.val)

theorem charge (hp : p.Prime) {A B : Point} (hj : j<a) (close' : close p j (B.1-A.1) (B.2-A.2)) :
    p^j ≤ costAt p a h A B := by
  have hpos := hp.pos
  let z : Ix p a := ⟨0,by positivity⟩
  let one : Ix p a := ⟨1,by have hpa : 0 < p^a := pow_pos hpos a; omega⟩
  have ne : z≠one := by intro e;have := congrArg Fin.val e;exact (by decide : (0:ℕ)≠1) this
  let g (i : Ix p a) : Point := if i=z then A else B
  have he : one ∈ selected p a j g z := mem_filter.mpr ⟨mem_univ _,by simpa [g,ne.symm]⟩
  have hz := degree_ge hp hj h he
  simpa [degree,mark,g,ne,ne.symm,costAt,fee] using hz

theorem limit (hp : p.Prime) (ha : 0<a) (c : Cap (p^a) (p^(a+h)) f)
    (S : Finset (Fin k)) (out : u∉S) :
    (∑ i ∈ S, costAt p a h (f u) (f i)) ≤ h*(p^a-p^(a-1))+p^(a-1) := by
  have single (v : Point) : (∑ i ∈ S, fee p a h (f u) (f i) v) ≤ 1 := by
    unfold fee
    rw [← card_filter]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi,t,tx,ty⟩ := mem_filter.mp hi
    obtain ⟨mj,l,lx,ly⟩ := mem_filter.mp hj
    by_contra ne
    exact c u i j (fun e => out (e.symm ▸ mi)) (fun e => out (e.symm ▸ mj)) ne
      ⟨t,l,v.1,v.2,tx,ty,lx,ly⟩
  obtain ⟨hu,hn⟩ := sizes hp ha
  unfold costAt
  rw [sum_add_distrib,←hu,←hn]
  apply Nat.add_le_add
  · rw [sum_comm]
    have he : h*(units p a).card = ∑ _l ∈ range h, (units p a).card := by simp
    rw [he]
    apply sum_le_sum
    intro l _
    rw [sum_comm]
    simpa using sum_le_card_nsmul (units p a)
      (fun t => ∑ i ∈ S, fee p a h (f u) (f i) (t.val,(p:ℤ)^(l+1))) 1
      (fun _ _ => single _)
  rw [sum_comm]
  simpa using sum_le_card_nsmul (nonunits p a)
    (fun t => ∑ i ∈ S, fee p a h (f u) (f i) (1,(p:ℤ)^h*t.val)) 1
    (fun _ _ => single _)

def long (p a : ℕ) (A B : Point) := hits (p^a) (B.1-A.1) (B.2-A.2)

theorem capacity {n : ℕ} (c : Cap (p^a) n f)
    (S : Finset (Fin k)) (out : u∉S) :
    (∑ i ∈ S, long p a (f u) (f i)) ≤ p^a := by
  unfold long hits
  rw [sum_comm]
  have small (t : Fin (p^a)) : (∑ i ∈ S, if (f i).1-(f u).1 ≡ (t.val:ℤ)*((f i).2-(f u).2)
      [ZMOD (p^a:ℕ)] then 1 else 0 : ℕ) ≤ 1 := by
    rw [←card_filter]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨mi,ei⟩ := mem_filter.mp hi
    obtain ⟨mj,ej⟩ := mem_filter.mp hj
    by_contra ne
    exact c u i j (fun e => out (e.symm ▸ mi)) (fun e => out (e.symm ▸ mj)) ne
      ⟨(f i).2-(f u).2,(f j).2-(f u).2,t.val,1,
        by rw [mul_comm];exact ei,by simp,by rw [mul_comm];exact ej,by simp⟩
  simpa using sum_le_sum (s:=univ) (fun t _ => small t)

theorem lower (hp : p.Prime) {A B : Point} (hj : j<a)
    (x : (p:ℤ)^j ∣ B.1-A.1) (y : (p:ℤ)^j ∣ B.2-A.2)
    (ne : ¬ (p:ℤ)^(j+1) ∣ B.2-A.2) : long p a A B = p^j := by
  have hpos := hp.pos
  rw [long,hits_eq (by positivity),gcd_at hp hj y ne]
  simp [x]

#print axioms charge
#print axioms limit
#print axioms capacity
end Torus.PrimeBudget
