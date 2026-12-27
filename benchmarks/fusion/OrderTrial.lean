-- Test fixture only. Inserted immediately before the open workload's main.
-- This is the shadow proposal written out for a controlled source comparison.
def fusedReport (os : List Order) : Nat :=
  let shipped := os.filter (·.shipped)
  let large := shipped.filter (·.amount > 2500)
  let revenue := shipped.foldl (fun a o => a + o.amount) 0
  let vip := large.foldl (fun a o => a + o.customer + 1) 0
  let pending := (os.filter (!·.shipped)).length
  let top := large.reverse.take 10 |>.foldl (fun a o => a * 3 + o.amount) 0
  revenue + vip + pending + top

theorem report_eq : report = fusedReport := by
  funext os
  unfold report fusedReport
  simp only [List.foldl_map]
