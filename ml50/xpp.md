# Dynamics X++ transactions (#155)

Run `lake build --wfail ML50.XPlusPlus` then `ruby test/ml50_xpp_test.rb`.
The model uses integer cents for exact two-place amounts. A missing
record is distinguished by RecId from a present zero-valued document.
Posting is permitted once if the resulting amount is nonnegative.
Capture both the staged buffer and a fresh read after the transaction.

The candidate class needs a dedicated, isolated Dynamics 365 Finance
and Operations test model. Create a TempDB table ML155Invoice with
InvoiceId (integer, unique index), Amount (real, two decimals) and
Posted (NoYes). Never bind this fixture to a persistent business table.
The class assumes a fresh temporary table per call, no outer transaction
and a select for update at the same transaction level as the write.
See [transactional integrity](https://learn.microsoft.com/en-us/dynamics365/fin-ops-core/dev-itpro/dev-ref/xpp-data/xpp-transaction).

Keep the raw execution log and target build metadata. Export just the
384 ML155 messages in order, then run `ruby tools/ml50_xpp.rb trace.txt`.
The checker tests log contents. It does not authenticate a Dynamics
instance. No licensed Dynamics run, metadata extraction, general X++
frontend or reverse emission is attested. The class needs compilation
on the target. The kernel proof covers the abstract commit and rollback
semantics, not runtime buffer lifetimes or real-to-decimal conversion.
